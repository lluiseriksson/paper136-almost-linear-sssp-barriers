# Paper 136 — Exact Radial Excursion Thresholds, $p$-Band Tower Conservation, the Unconditional Las Vegas $\Omega(N\log\log\log N)$ Octave-Decision Barrier, and 172-Order-of-Magnitude Outer Threshold Sharpening for Almost-Linear SSSP

**Author:** Lluis Eriksson  
**License:** MIT (code, proofs, certificates) / CC-BY-4.0 (manuscript)

## Overview

Building on the breakthrough $O(m + n\log\log\log n)$ randomized undirected single-source shortest path (SSSP) algorithm of Gholami and Hajiaghayi (`arXiv:2611.34911v1`), this repository proves and machine-checks four sharp structural, lower-bound, and quantitative results:

1. **Exact Generalized Radial Excursion Threshold & Tightness (Sharpening Lemmas 5.5, 8.1, 8.2):** Using the two-sided peak lower bound $L \ge \frac{2M - J_x - J_y}{1+\alpha}$ under detour ratio $d_e \le \alpha w_e$, we establish the exact sharp critical shell ratio $K_{\mathrm{crit}}(\alpha) = \frac{2}{1-\alpha}$ with a tight 3-vertex witness at equality. At $\alpha = \frac{1}{2}$, this yields $K_{\mathrm{crit}}(1/2) = 4$, minimal integer $K = 5$, and minimal power-of-two $K = 8$ (halving Lemma 8.1's $K = 16$, cutting Lemma 8.2's bottleneck constant $4K^2 h$ by $4\times$ and $K^4$ by $16\times$).
2. **$p$-Band Disjoint-Set & $p$-Pass MST Tower Conservation Law (Generalizing Lemmas 3.5 & 3.6):** Proves exact $p$-band reparenting work $W_p \le pQ + k(b_1 + p - 1) = O(pQ + k\log^{(p)} k)$, showing that the $\log\log\log n$ factor is *not* intrinsic to disjoint-set/MST subroutines.
3. **Unconditional Las Vegas $\Omega(N\log\log\log N)$ Linear-Decision-Tree Barrier for $M$-Octave Classification (Lemmas 7.3 & 8.4):** Combines exact complete-tree external path length $\mathrm{epl}(T) \ge (k+2)L - 2^{k+1}$, dyadic midpoint injectivity ($L \ge M^N$), and Yao's minimax principle to prove that *any* Las Vegas comparison-addition algorithm classifying $N$ real weights into $M = \Theta(\log\log N)$ dyadic octaves requires $\ge N\lfloor \log_2 M\rfloor = \Omega(N\log\log\log N)$ expected comparisons.
4. **Moore 2-Core Peeling Halving & 172-Order-of-Magnitude Outer Threshold Sharpening (Lemmas 6.2, 6.8 & Algorithm 8):** Halves Lemma 6.2's critical-edge witness path length from $4\lceil\log_2(t+2)\rceil + 3$ to $2r$ (girth $> 2r+1$, $3\cdot 2^r - 2 > t$) while tightening $|E| \le 2t - 3$; certifies inside Lean 4 that Algorithm 8's $N > L_N^{64}$ guard activates only at $N_0(64) = 589^{64} + 1 \approx 1.938 \times 10^{177}$, whereas $b = L_N^4$ drops the exact crossover 172+ orders of magnitude to $N_0(4) = 17^4 + 1 = 83{,}522$ (and local $2L_N^4$ to $209{,}953$).

## Reproducibility

```bash
lean -DwarningAsError=true lean/AlmostLinearSSSPBarriers.lean
python verification/verify_sssp_barriers.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
tectonic paper/main.tex
```
