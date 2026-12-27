# Absolute convergence with an integrable finite-place factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, p. 1226, use compact cuts on height fibres. X.7.2,
pp. 1228–1230, inserts a local factor in an adelic Levi test. X.7.3,
pp. 1231–1233, studies absolute convergence of the series in X.7.2 (3).
`PlaceSeries.Statement` gives a sufficient criterion for the finite-place
term by the elliptic derivative method.

## Data

Take the adelic discrete model of the Levi and counted discrete spectra
for its main and proper terms. At a finite place $p$ take a local component
$C$ satisfying `FinitePlaceHeight.Spans`. In the rational chart take an
almost compact function $g$ for the twisted height, **integrable for local
Haar measure**, and an adelic test $v$. The integrability hypothesis must
be checked on the chosen representative in applications. No claim is made
that it holds for every representative of an epsilon class.

The statement assumes the indicated results on projection and compact
height pieces, the separation of derivatives, and the derivative criterion
`LeviConvergence.Statement` with its spectral and analytic inputs.

## Conclusions

There is a `LeviPeak.Cut` with underlying function
$h(C.\mathrm{single}(x)z)=g(x)v(z)$ for $z$ trivial at $p$. Its smooth
cutoffs preserve the outside units of $v$ whenever the set of included
finite places contains $p$.

For every level system and finite set of places, write $H_j(X)$ for the
normalized coefficient of the cut at height $X$, indexed by the pair of
infinitesimal character and outside Hecke character. Each $H_j$ is
continuous and integrable. The transforms are integrable and satisfy

$$\sum_j \int |\widehat H_j(r)|\,dr < \infty.$$

At every $X$ the inverse Fourier integral equals $H_j(X)$ and bounds its
absolute value by $\int |\widehat H_j(r)|\,dr$. In particular the series
of height coefficients is summable at every height with the same
summable majorant. The statement treats a single distinguished finite
place and leaves the archimedean epsilon term separate.
