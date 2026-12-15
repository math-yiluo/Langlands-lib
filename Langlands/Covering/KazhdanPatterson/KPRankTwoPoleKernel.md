# The paired oscillatory pole on a real spectral line

For the rank-two truncation calculation, two oscillatory terms can share a
simple pole at zero. This module gives an internal Fourier normalization for
their difference. Define `poleKernel R` by taking the Fourier transform of
the indicator of $(-R,R]$. Direct integration of the exponential in
`poleKernel_eq` gives, for $R\ge 0$ and $s\ne 0$,

$$
K_R(s)=\frac{e^{2\pi i R s}-e^{-2\pi i R s}}{2\pi i s}.
$$

Thus the oscillations $e^{\pm 2irs}$ correspond to $R=r/\pi$.
The Fourier definition supplies a value at the removable singularity.

For integrable $f$, `integral_mul_poleKernel` moves the Fourier transform
from the interval indicator to $f$ using the bilinear Fourier identity.
Consequently

$$
\int_{\mathbb R} f(s) K_R(s)\,ds = \int_{-R}^R \widehat f(t)\,dt.
$$

If $\widehat f$ is integrable and $f$ is continuous at zero, exhaustion of
the real line followed by Fourier inversion gives the limit $f(0)$.
The right hand side is bounded in absolute value by $\|\widehat f\|_1$,
independently of the nonnegative cutoff.

For a family $d_i$ with these properties and summable Fourier norms,
`tendsto_tsum_mul_poleKernel` uses this bound for dominated convergence
of the series of integrals. The limit is $\sum_i d_i(0)$.
`summable_poleValues` passes the bound to the limit on each line to
justify summability of these point values.
