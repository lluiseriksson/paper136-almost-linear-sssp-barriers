"""Generate 3 publication-grade 300-DPI figures for Paper 136:
Exact Radial Excursion Thresholds, p-Band Tower Conservation,
the Unconditional Las Vegas Omega(N log log log N) Octave-Decision Barrier,
and 172-Order-of-Magnitude Outer Threshold Sharpening for Almost-Linear SSSP.
"""
from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    """Exact Generalized Radial Excursion Threshold K_crit(alpha) & K=8 vs K=16 Sharpening."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    alphas = np.linspace(0.0, 0.80, 200)
    k_two = 2.0 / (1.0 - alphas)
    # One-sided bound L >= (M - M/K)/(1+alpha): detour 2M/K + alpha*L < L iff (1-alpha)/(1+alpha)*(1 - 1/K) > 2/K
    # iff K > 1 + 2*(1+alpha)/(1-alpha) = (3 + alpha)/(1 - alpha)
    k_one = (3.0 + alphas) / (1.0 - alphas)

    ax1.plot(alphas, k_one, "--", color="#dc3545", linewidth=2.0,
             label=r"One-sided bound (Lemma 8.1 style): $K > \frac{3+\alpha}{1-\alpha}$")
    ax1.plot(alphas, k_two, "-", color="#198754", linewidth=2.3,
             label=r"Two-sided exact threshold (Thm. 2.1): $K_{\mathrm{crit}}(\alpha) = \frac{2}{1-\alpha}$")
    ax1.fill_between(alphas, k_two, k_one, color="#d1e7dd", alpha=0.55,
                     label=r"Newly certified valid shell ratios")

    ax1.scatter([0.5], [16.0], color="#dc3545", marker="X", s=90, zorder=6,
                label=r"Gholami--Hajiaghayi Lemma 8.1 ($K=16$ at $\alpha=1/2$)")
    ax1.scatter([0.5], [8.0], color="#0d6efd", marker="D", s=85, zorder=6,
                label=r"Minimal power-of-two $K=8$ ($4\times$ smaller $4K^2h$)")
    ax1.scatter([0.5], [4.0], color="#198754", marker="o", s=75, zorder=6,
                label=r"Exact tight 3-vertex barrier $K_{\mathrm{crit}}(1/2) = 4$")

    ax1.axvline(0.5, color="#6c757d", linestyle=":", linewidth=1.1)
    ax1.set_xlim(0.0, 0.82)
    ax1.set_ylim(0.0, 22.0)
    ax1.set_xlabel(r"Detour certificate ratio $\alpha$ ($d_e \leq \alpha w_e$)")
    ax1.set_ylabel(r"Shell ratio $K$")
    ax1.set_title(r"(a) Exact Radial Excursion Threshold $K_{\mathrm{crit}}(\alpha) = \frac{2}{1-\alpha}$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.0)

    # Right panel: Bottleneck constant comparison at alpha = 1/2
    labels = [r"$K$", r"$4K^2$ (Lem. 8.2)", r"$K^4$ (quartic)"]
    old_vals = [16, 1024, 65536]
    new_vals = [8, 256, 4096]
    x = np.arange(len(labels))
    w = 0.34
    b1 = ax2.bar(x - w / 2, old_vals, width=w, color="#dc3545", edgecolor="#222", label=r"Lemma 8.1 ($K = 16$)")
    b2 = ax2.bar(x + w / 2, new_vals, width=w, color="#198754", edgecolor="#222", label=r"Sharpened power-of-two ($K = 8$)")
    ax2.set_yscale("log")
    ax2.set_ylim(1, 3e5)
    for bar, val in zip(b1, old_vals):
        ax2.text(bar.get_x() + bar.get_width() / 2, val * 1.25, f"{val:,}", ha="center", va="bottom", fontsize=8.0)
    for bar, val, fac in zip(b2, new_vals, [r"$\div 2$", r"$\div 4$", r"$\div 16$"]):
        ax2.text(bar.get_x() + bar.get_width() / 2, val * 1.25, f"{val:,}\n({fac})", ha="center", va="bottom",
                 fontsize=7.8, color="#146c43", fontweight="bold")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=9.2)
    ax2.set_ylabel(r"Structural constant (log scale)")
    ax2.set_title(r"(b) Structural Constant Reduction at $\alpha = 1/2$")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_radial_excursion_threshold_sharpening.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """p-Band Tower Conservation vs. Unconditional Las Vegas Octave-Decision Barrier."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Left panel: Exact per-item DS/MST coefficient b1 + (p-1) across log2(k)
    exps = [10, 20, 40, 64, 128, 256, 512, 1024]
    def ceil_log2(x: int) -> int:
        return (x - 1).bit_length()
    def b1_for(exp: int, p: int) -> int:
        cur = exp + 2  # L_k + 1 for k = 2^exp
        for _ in range(p - 1):
            cur = ceil_log2(cur + 1)
        return cur

    p2_vals = [b1_for(e, 2) for e in exps]
    p3_vals = [b1_for(e, 3) for e in exps]
    p4_vals = [b1_for(e, 4) for e in exps]
    x = np.arange(len(exps))

    ax1.plot(x, p2_vals, "s--", color="#dc3545", linewidth=2.0, markersize=6, label=r"$p=2$ bands: $b_1 = \Theta(\log\log k)$")
    ax1.plot(x, p3_vals, "o-", color="#fd7e14", linewidth=2.1, markersize=6, label=r"$p=3$ bands (Lem. 3.6): $b_1 = \Theta(\log^{(3)} k)$")
    ax1.plot(x, p4_vals, "D-", color="#198754", linewidth=2.2, markersize=6, label=r"$p=4$ bands (Thm. 3.1): $b_1 = \Theta(\log^{(4)} k)$")
    ax1.set_xticks(x)
    ax1.set_xticklabels([rf"$2^{{{e}}}$" for e in exps], fontsize=8.4)
    ax1.set_ylim(0.5, 13.0)
    ax1.set_xlabel(r"Number of items $k$")
    ax1.set_ylabel(r"Lowest band threshold $b_1(k, p)$")
    ax1.set_title(r"(a) $p$-Band Disjoint-Set Tower Conservation")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.6)

    # Right panel: Exact minimum average comparison depth epl(T)/L across leaf counts L = 2..64
    Ls = np.arange(2, 65)
    min_avg = []
    floor_log = []
    exact_log = np.log2(Ls)
    for L in Ls:
        k = int(L).bit_length() - 1
        epl = (k + 2) * int(L) - (1 << (k + 1))
        min_avg.append(epl / float(L))
        floor_log.append(float(k))

    ax2.plot(Ls, min_avg, "-", color="#0d6efd", linewidth=2.3,
             label=r"Exact tree lower bound $\frac{(k+2)L - 2^{k+1}}{L}$ (Thm. 4.1)")
    ax2.plot(Ls, exact_log, "--", color="#198754", linewidth=1.7, label=r"Information-theoretic $\log_2 L$")
    ax2.step(Ls, floor_log, where="post", color="#6c757d", linestyle=":", linewidth=1.6,
             label=r"Guaranteed integer floor $\lfloor \log_2 L \rfloor$")

    # Highlight M=4, N=2 (L=16) and M=4, N=3 (L=64)
    ax2.scatter([16, 64], [4.0, 6.0], color="#dc3545", s=70, zorder=6,
                label=r"Dyadic octave grids $M^N$ ($4^2=16, 4^3=64$)")
    ax2.set_xlim(1, 66)
    ax2.set_ylim(0.8, 6.6)
    ax2.set_xlabel(r"Distinct octave profiles $L = M^N$")
    ax2.set_ylabel(r"Minimum expected comparison depth")
    ax2.set_title(r"(b) Unconditional Las Vegas Octave-Decision Barrier")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_pband_tower_and_octave_decision_barrier.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Moore 2-Core Peeling Girth Halving & 172-Order-of-Magnitude Outer Threshold Drop."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Left panel: Halved girth g = 2r + 1 vs Lemma 6.2 girth g = 4*ceil(log2(t+2)) + 3
    ts = [4, 8, 16, 64, 256, 1024, 65536, 1048576]
    def ceil_log2(x: int) -> int:
        return (x - 1).bit_length()
    g_old = [4 * ceil_log2(t + 2) + 3 for t in ts]
    g_new = []
    for t in ts:
        r = 0
        while 3 * (1 << r) - 2 <= t:
            r += 1
        g_new.append(2 * r)

    x = np.arange(len(ts))
    ax1.plot(x, g_old, "s--", color="#dc3545", linewidth=2.1, markersize=6,
             label=r"Lemma 6.2 witness path $g = 4\lceil\log_2(t+2)\rceil + 3$ ($|E| \leq 2t$)")
    ax1.plot(x, g_new, "o-", color="#198754", linewidth=2.3, markersize=6,
             label=r"Exact 2-core Moore witness $g = 2r$ (girth $> 2r+1$, $|E| \leq 2t-3$)")
    ax1.fill_between(x, g_new, g_old, color="#d1e7dd", alpha=0.55)
    ax1.set_xticks(x)
    ax1.set_xticklabels([r"$2^2$", r"$2^3$", r"$2^4$", r"$2^6$", r"$2^8$", r"$2^{10}$", r"$2^{16}$", r"$2^{20}$"], fontsize=8.4)
    ax1.set_ylim(0, 96)
    ax1.set_xlabel(r"Pivot graph size $t$")
    ax1.set_ylabel(r"Critical-edge witness path length $g$")
    ax1.set_title(r"(a) Moore 2-Core Peeling: $>2\times$ Witness-Path Reduction")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.4)

    # Right panel: Exact log10(N_0(e)) across separator exponent e in {2,3,4,6,8,16,32,64}
    es = [2, 3, 4, 6, 8, 16, 32, 64]
    log10_n0 = []
    for e in es:
        L = 1
        while (1 << L) - 2 <= (L ** e):
            L += 1
        log10_n0.append(e * np.log10(float(L)))

    ax2.plot(es, log10_n0, "o-", color="#0d6efd", linewidth=2.2, markersize=6.5,
             label=r"Exact crossover $\log_{10} N_0(e)$ ($N > L_N^e$)")
    ax2.scatter([64], [log10_n0[-1]], color="#dc3545", marker="X", s=110, zorder=6,
                label=r"Algorithm 8 ($e=64$): $N_0 = 589^{64}+1 \approx 1.94\times 10^{177}$")
    ax2.scatter([4], [log10_n0[2]], color="#198754", marker="D", s=95, zorder=6,
                label=r"Sharpened ($e=4$): $N_0 = 17^4+1 = 83{,}522$")
    ax2.axhline(80.0, color="#6c757d", linestyle=":", linewidth=1.3,
                label=r"Atoms in observable universe ($\sim 10^{80}$)")

    ax2.annotate("172+ orders of\nmagnitude drop", xy=(4.5, 6.0), xytext=(22, 28),
                 arrowprops=dict(arrowstyle="->", color="#146c43", lw=1.4),
                 fontsize=8.3, color="#146c43", fontweight="bold")
    ax2.set_xlim(0, 68)
    ax2.set_ylim(0, 200)
    ax2.set_xlabel(r"Separator polylog exponent $e$ ($b = L_N^e$)")
    ax2.set_ylabel(r"$\log_{10} N_0(e)$ (minimum active graph size)")
    ax2.set_title(r"(b) 172-Order Outer Threshold Sharpening ($e=64 \to 4$)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=7.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_moore_peeling_and_outer_threshold_drop.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_PAPER136")
