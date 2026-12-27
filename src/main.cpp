#include <Geode/Geode.hpp>
#include <Geode/modify/LevelInfoLayer.hpp>
#include <Geode/modify/PlayLayer.hpp>
#include <Geode/modify/CCDirector.hpp>
#include <Geode/modify/AppDelegate.hpp>
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GLES2/gl2.h>
#include <media/NdkMediaCodec.h>
#include <media/NdkMediaMuxer.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <unistd.h>
#include <chrono>
#include <mutex>
using namespace geode::prelude;
using Clock = std::chrono::steady_clock;

static bool g_armed = false, g_on = false, g_muxing = false;
static AMediaCodec *g_video, *g_audio;
static AMediaMuxer* g_mux;
static int g_fd, g_vTrack, g_aTrack, g_rate, g_w, g_h;
static int64_t g_frames, g_lastVideo;
static Clock::time_point g_start;
static EGLDisplay g_dpy; static EGLContext g_ctx; static EGLSurface g_surf;
static ANativeWindow* g_window;
static GLuint g_tex, g_prog;
static FMOD::DSP* g_dsp;
static std::mutex g_lock;
static std::vector<int16_t> g_pcm;

// Taps the game's own output, so the microphone is never used
static FMOD_RESULT F_CALL tap(FMOD_DSP_STATE*, float* in, float* out, unsigned len, int ch, int*) {
    memcpy(out, in, len * ch * sizeof(float));
    std::lock_guard l(g_lock);
    for (unsigned i = 0; i < len; i++)
        for (int c = 0; c < 2; c++)
            g_pcm.push_back(std::clamp(in[i * ch + std::min(c, ch - 1)], -1.f, 1.f) * 32767);
    return FMOD_OK;
}

static void drain(AMediaCodec* codec, int& track, bool end) {
    AMediaCodecBufferInfo info;
    for (int tries = 0; tries < 200;) {
        if (track >= 0 && !g_muxing) return;
        auto i = AMediaCodec_dequeueOutputBuffer(codec, &info, end ? 10000 : 0);
        if (i == AMEDIACODEC_INFO_OUTPUT_FORMAT_CHANGED) {
            auto f = AMediaCodec_getOutputFormat(codec);
            track = AMediaMuxer_addTrack(g_mux, f);
            AMediaFormat_delete(f);
            if (g_vTrack >= 0 && g_aTrack >= 0) g_muxing = AMediaMuxer_start(g_mux) == AMEDIA_OK;
        } else if (i >= 0) {
            size_t size;
            auto data = AMediaCodec_getOutputBuffer(codec, i, &size);
            if (g_muxing && info.size && !(info.flags & 2)) // 2 = codec config
                AMediaMuxer_writeSampleData(g_mux, track, data, &info);
            AMediaCodec_releaseOutputBuffer(codec, i, false);
            if (info.flags & AMEDIACODEC_BUFFER_FLAG_END_OF_STREAM) return;
        } else if (!end) return;
        else tries++;
    }
}

static void feedAudio(bool end) {
    std::lock_guard l(g_lock);
    size_t used = 0;
    while (used < g_pcm.size() || end) {
        auto i = AMediaCodec_dequeueInputBuffer(g_audio, end ? 10000 : 0);
        if (i < 0) break;
        size_t cap;
        auto buf = AMediaCodec_getInputBuffer(g_audio, i, &cap);
        size_t n = std::min(cap / 4 * 2, g_pcm.size() - used);
        memcpy(buf, g_pcm.data() + used, n * 2);
        bool last = end && used + n == g_pcm.size();
        AMediaCodec_queueInputBuffer(g_audio, i, 0, n * 2, g_frames * 1000000 / g_rate,
            last ? AMEDIACODEC_BUFFER_FLAG_END_OF_STREAM : 0);
        used += n; g_frames += n / 2;
        if (last) break;
    }
    g_pcm.erase(g_pcm.begin(), g_pcm.begin() + used);
}

static AMediaCodec* makeCodec(char const* mime, std::initializer_list<std::pair<char const*, int>> keys) {
    auto f = AMediaFormat_new();
    AMediaFormat_setString(f, "mime", mime);
    for (auto& [k, v] : keys) AMediaFormat_setInt32(f, k, v);
    auto c = AMediaCodec_createEncoderByType(mime);
    if (c && AMediaCodec_configure(c, f, nullptr, nullptr, AMEDIACODEC_CONFIGURE_FLAG_ENCODE) != AMEDIA_OK) {
        AMediaCodec_delete(c); c = nullptr;
    }
    AMediaFormat_delete(f);
    return c;
}

static GLuint shader(GLenum type, char const* src) {
    auto s = glCreateShader(type);
    glShaderSource(s, 1, &src, nullptr);
    glCompileShader(s);
    return s;
}

static void cleanup() {
    if (g_dsp) {
        FMODAudioEngine::sharedEngine()->m_system->lockDSP();
        FMOD::ChannelGroup* master;
        FMODAudioEngine::sharedEngine()->m_system->getMasterChannelGroup(&master);
        master->removeDSP(g_dsp);
        FMODAudioEngine::sharedEngine()->m_system->unlockDSP();
        g_dsp->release(); g_dsp = nullptr;
    }
    for (auto c : {g_video, g_audio}) if (c) { AMediaCodec_stop(c); AMediaCodec_delete(c); }
    if (g_mux) { if (g_muxing) AMediaMuxer_stop(g_mux); AMediaMuxer_delete(g_mux); close(g_fd); }
    if (g_surf) eglDestroySurface(g_dpy, g_surf);
    if (g_ctx) eglDestroyContext(g_dpy, g_ctx);
    if (g_window) ANativeWindow_release(g_window);
    if (g_tex) glDeleteTextures(1, &g_tex);
    g_video = g_audio = nullptr; g_mux = nullptr; g_surf = nullptr; g_ctx = nullptr;
    g_window = nullptr; g_tex = 0; g_on = g_muxing = false; g_pcm.clear();
}

static bool begin() {
    auto lib = dlopen("libmediandk.so", RTLD_NOW);
    auto createSurface = (media_status_t(*)(AMediaCodec*, ANativeWindow**))dlsym(lib, "AMediaCodec_createInputSurface");
    if (!createSurface) return false; // needs Android 8+
    auto system = FMODAudioEngine::sharedEngine()->m_system;
    system->getSoftwareFormat(&g_rate, nullptr, nullptr);

    g_video = makeCodec("video/avc", {{"width", 1280}, {"height", 720}, {"color-format", 0x7F000789},
        {"bitrate", 12000000}, {"frame-rate", 60}, {"i-frame-interval", 1}});
    g_audio = makeCodec("audio/mp4a-latm", {{"sample-rate", g_rate}, {"channel-count", 2},
        {"bitrate", 192000}, {"aac-profile", 2}});
    if (!g_video || !g_audio || createSurface(g_video, &g_window) != AMEDIA_OK) return false;

    g_dpy = eglGetCurrentDisplay();
    auto oldCtx = eglGetCurrentContext();
    auto draw = eglGetCurrentSurface(EGL_DRAW), read = eglGetCurrentSurface(EGL_READ);
    EGLint attrs[] = {EGL_RED_SIZE, 8, EGL_GREEN_SIZE, 8, EGL_BLUE_SIZE, 8,
        EGL_RENDERABLE_TYPE, EGL_OPENGL_ES2_BIT, 0x3142 /* recordable */, 1, EGL_NONE};
    EGLint ver[] = {EGL_CONTEXT_CLIENT_VERSION, 2, EGL_NONE};
    EGLConfig cfg; EGLint count = 0;
    if (!eglChooseConfig(g_dpy, attrs, &cfg, 1, &count) || !count) return false;
    g_ctx = eglCreateContext(g_dpy, cfg, oldCtx, ver);
    g_surf = eglCreateWindowSurface(g_dpy, cfg, g_window, nullptr);
    if (!g_ctx || !g_surf) return false;

    GLint vp[4], oldTex;
    glGetIntegerv(GL_VIEWPORT, vp);
    auto frame = CCEGLView::get()->getFrameSize();
    g_w = frame.width; g_h = frame.height;
    glGetIntegerv(GL_TEXTURE_BINDING_2D, &oldTex);
    glGenTextures(1, &g_tex);
    glBindTexture(GL_TEXTURE_2D, g_tex);
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGB, g_w, g_h, 0, GL_RGB, GL_UNSIGNED_BYTE, nullptr);
    for (auto p : {GL_TEXTURE_MIN_FILTER, GL_TEXTURE_MAG_FILTER}) glTexParameteri(GL_TEXTURE_2D, p, GL_LINEAR);
    for (auto p : {GL_TEXTURE_WRAP_S, GL_TEXTURE_WRAP_T}) glTexParameteri(GL_TEXTURE_2D, p, GL_CLAMP_TO_EDGE);
    glBindTexture(GL_TEXTURE_2D, oldTex);

    eglMakeCurrent(g_dpy, g_surf, g_surf, g_ctx);
    g_prog = glCreateProgram();
    glAttachShader(g_prog, shader(GL_VERTEX_SHADER,
        "attribute vec2 p;varying vec2 t;void main(){t=p*0.5+0.5;gl_Position=vec4(p,0,1);}"));
    glAttachShader(g_prog, shader(GL_FRAGMENT_SHADER,
        "precision mediump float;varying vec2 t;uniform sampler2D s;void main(){gl_FragColor=texture2D(s,t);}"));
    glBindAttribLocation(g_prog, 0, "p");
    glLinkProgram(g_prog);
    eglMakeCurrent(g_dpy, draw, read, oldCtx);

    auto path = Mod::get()->getSaveDir() / fmt::format("level-{}.mp4", std::time(nullptr));
    g_fd = open(geode::utils::string::pathToString(path).c_str(), O_CREAT | O_RDWR | O_TRUNC, 0644);
    if (g_fd < 0) return false;
    g_mux = AMediaMuxer_new(g_fd, AMEDIAMUXER_OUTPUT_FORMAT_MPEG_4);
    AMediaCodec_start(g_video); AMediaCodec_start(g_audio);
    g_vTrack = g_aTrack = -1; g_frames = 0; g_lastVideo = -1;

    FMOD_DSP_DESCRIPTION d{};
    d.pluginsdkversion = FMOD_PLUGIN_SDK_VERSION;
    d.numinputbuffers = d.numoutputbuffers = 1;
    d.read = tap;
    FMOD::ChannelGroup* master;
    system->getMasterChannelGroup(&master);
    if (system->createDSP(&d, &g_dsp) != FMOD_OK) return false;
    master->addDSP(FMOD_CHANNELCONTROL_DSP_HEAD, g_dsp);
    g_start = Clock::now();
    return g_on = true;
}

static void capture() {
    auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - g_start).count();
    feedAudio(false);
    drain(g_audio, g_aTrack, false);
    drain(g_video, g_vTrack, false);
    if (ns - g_lastVideo < 15000000) return; // cap at about 60 fps
    g_lastVideo = ns;

    GLint oldTex;
    glGetIntegerv(GL_TEXTURE_BINDING_2D, &oldTex);
    glBindTexture(GL_TEXTURE_2D, g_tex);
    glCopyTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, 0, 0, g_w, g_h);
    glBindTexture(GL_TEXTURE_2D, oldTex);
    glFlush();

    auto ctx = eglGetCurrentContext();
    auto draw = eglGetCurrentSurface(EGL_DRAW), read = eglGetCurrentSurface(EGL_READ);
    eglMakeCurrent(g_dpy, g_surf, g_surf, g_ctx);
    float s = std::min(1280.f / g_w, 720.f / g_h);
    int w = g_w * s, h = g_h * s;
    static float const quad[] = {-1, -1, 1, -1, -1, 1, 1, 1};
    glClear(GL_COLOR_BUFFER_BIT);
    glViewport((1280 - w) / 2, (720 - h) / 2, w, h);
    glUseProgram(g_prog);
    glBindTexture(GL_TEXTURE_2D, g_tex);
    glVertexAttribPointer(0, 2, GL_FLOAT, false, 0, quad);
    glEnableVertexAttribArray(0);
    glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
    static auto setTime = (PFNEGLPRESENTATIONTIMEANDROIDPROC)eglGetProcAddress("eglPresentationTimeANDROID");
    if (setTime) setTime(g_dpy, g_surf, ns);
    eglSwapBuffers(g_dpy, g_surf);
    eglMakeCurrent(g_dpy, draw, read, ctx);
}

static void finish() {
    g_armed = false;
    if (!g_on) return;
    auto lib = dlopen("libmediandk.so", RTLD_NOW);
    auto eos = (media_status_t(*)(AMediaCodec*))dlsym(lib, "AMediaCodec_signalEndOfInputStream");
    if (eos) eos(g_video);
    feedAudio(true);
    drain(g_audio, g_aTrack, true);
    drain(g_video, g_vTrack, true);
    bool ok = g_muxing;
    cleanup();
    Notification::create(ok ? "Video saved!" : "Recording failed")->show();
}

class $modify(CCDirector) {
    void drawScene() {
        CCDirector::drawScene();
        if (g_armed && !g_on && PlayLayer::get() && !begin()) {
            g_armed = false; cleanup();
            Notification::create("Can't record on this phone")->show();
        }
        if (g_on) capture();
    }
};

class $modify(RecordInfo, LevelInfoLayer) {
    bool init(GJGameLevel* level, bool challenge) {
        if (!LevelInfoLayer::init(level, challenge)) return false;
        g_armed = false;
        auto menu = this->getChildByID("play-menu");
        if (!menu) return true;
        auto play = menu->getChildByID("play-button");
        if (!play) return true;
        auto btn = CCMenuItemSpriteExtra::create(CCSprite::create("record.png"_spr), this,
            menu_selector(RecordInfo::onRecord));
        btn->setPosition(play->getPosition() + ccp(-64, -20));
        menu->addChild(btn);
        return true;
    }
    void onRecord(CCObject*) {
        g_armed = true;
        Notification::create("Recording starts with the level")->show();
        auto menu = this->getChildByID("play-menu");
        LevelInfoLayer::onPlay(menu->getChildByID("play-button"));
    }
};

class $modify(PlayLayer) {
    void onQuit() { finish(); PlayLayer::onQuit(); }
};

class $modify(AppDelegate) {
    void applicationDidEnterBackground() { finish(); AppDelegate::applicationDidEnterBackground(); }
};
