# Elliptic estimates for a fixed inducing Levi

`HeightEstimatesStatement` gives the analytic passage in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–472,
from a finite descent formula with Schwartz spectral summands to (1) and (2).
It uses the support projection in Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §6.4, (6) and the argument for (8).

Write $V=\mathbb R^n$. The parameter indices $\tau$ have prescribed sizes
$m(\tau)\geq0$. In `fixedHeightData` they all have parameter dimension $n$.
Let $T$ be a complex module with a topology, intended for compact smooth
tests with fixed support. Let $p:V\to B$ and $i:B\to V$ be adjoint real
linear maps for Euclidean inner products and let $b$ be a compact smooth
height test on $B$. The indices $k$ of a finite sum have complex coefficients
$d_k$ and projections $q_k:V\to C_k$ such that $(p,q_k)$ is injective.
Summands with zero descent coefficient can be omitted.

For each $k,\tau$ take a complex linear map $J_{k,\tau}:T\to\mathcal S(V)$.
Let $H_{k,\tau,f}$ be `heightCoefficient` of $J_{k,\tau}(f)$, using the
negative Fourier sign. Assume its support projects by $q_k$ into a fixed
compact $S_k$. For each natural $N$ suppose there are continuous seminorms
$\alpha_k$ on $T$ such that

$$
|J_{k,\tau}(f)(v)|(1+m(\tau))^N(1+\|v\|)^N\leq\alpha_k(f).
$$

The conclusion is a complex linear family $F$ given on all complex parameters
$w\in\mathbb C^n$ by

$$
F(f)_\tau(w)=\sum_k d_k\int_V e^{\sum_j w_j x_j}
 H_{k,\tau,f}(x)b(p x)\,dx.
$$

On $w=2\pi\mathrm i u$ this equals `spectralCutoff` of the sum, namely

$$
\int_B\sum_k d_k J_{k,\tau}(f)(u+i t)\,\widehat b(-t)\,dt,
$$

where $i t$ is application of the adjoint and the cutoff transform uses the
positive sign. Both measures are Euclidean volume. The family satisfies
[EllipticEstimates](PaleyWienerLift.md) for some common positive radius.
Thus it is entire, has the individual slice bounds of (1), and satisfies the
uniform continuous seminorm bound of (2) on the imaginary axis. These bounds
use the Euclidean norms of the complex Paley–Wiener coordinates.

This is a conditional analytic result. In the application, the indices of
summation, coefficients and spectral functions must be identified by descent,
with the stated injectivity, support, Schwartz regularity and estimates on
the spectral summands.
