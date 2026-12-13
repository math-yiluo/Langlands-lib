# Removing damping in the diagonal quadratic integral

This module derives the Euclidean stationary phase limit from the Fourier
pairing and Gaussian identities in `Langlands.Analysis.QuadraticGaussian`.
Write $K_b,C(b),D(b)$ for `kernel`, `factor`, `dual`.

`kernel_limit` proves continuity from the right at zero of
$$
 t\longmapsto\int K_{B(t)}(S(t)x)f(x)\,dx
$$
when $B,S$ are continuous at zero, $f$ is integrable and the real parts of
$B_j(t)$ are nonnegative for $t>0$. Pointwise continuity gives the limit
and `norm_kernel_le` gives the integrable majorant $|f|$.

Let every $b_j$ be purely imaginary and nonzero. Assume $g$ and
$x\mapsto\widehat g(sx)$ are integrable. In `boundary_pairing` take
$B_j(t)=t+b_j$ and apply `scaled_pairing` and `kernel_fourier` for $t>0$.
Then let $t$ decrease to zero on both sides. `kernel_limit` applies with
scale one on the original side and scale $s$ on the Fourier side, since
$D(B(t))$ has nonnegative real parts and tends to $D(b)$. The factor
$C(B(t))$ converges outside the integral. Uniqueness of limits gives
$$
 \int K_b(x)\widehat g(sx)\,dx=C(b)\int K_{D(b)}(sy)g(y)\,dy.
$$

In `diagonal_limit`, $g$ is the inverse Fourier transform of the smooth
compactly supported amplitude $a$ regarded as a Schwartz function.
Schwartz inversion gives $\widehat g=a$ and hence $\int g=a(0)$.
For each $s>0$ the dilated amplitude has compact support, so the identity
applies. A final application of `kernel_limit` on the right, with constant
coefficients and scale tending to zero, gives $C(b)a(0)$ since $K_{D(b)}(0)=1$.
