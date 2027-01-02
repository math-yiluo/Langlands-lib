# Difference estimates on smooth chart tests

`TraceSupportEstimateStatement` relates IX.8.4 (i)–(iv), printed
pp. 1119–1120, to IX.8.7 (1), (3)–(4), printed pp. 1130–1132, in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II (PDF pp. 559–560 and 570–572). It concerns the regular chart
and the smooth integrated expansion of `D.epsilon h` on compact-finite
classes. The auxiliary functions are written in the inverse-character
trivialization. The geometric orbital evaluations are assumed continuous
on that chart and `H.μ` is additive Haar.

First, the smooth spectral coefficients respect subtraction of auxiliary
tests. This uses `TraceEstimatesStatement` and `AffineSeparationStatement`
with the bilinear pairing and inverse scalar convention of `AffineSpectrum`.

Fix a spectral derivative order $m$. `Chart.CommonEstimate` assumes a
single $P$ in `T.Semi` such that for each plane $i$ and order $j\le m$
there exist $C>0$ and $d\in\mathbb N$ with
$$
 \delta(\varphi)^d\|D^ju_i(\varphi)(x)\|\le C P(\varphi).
$$
Here $P$ is a finite nonnegative combination of suprema of directional
derivatives, and $\delta(\varphi)$ is the discriminant infimum on the
closed support, set to one for empty support. This is the common family of
input derivatives in (4), in operator norm form with the constants and
exponent allowed to vary by plane and order. The separate rapid estimates
of IX.8.4 (ii) alone give no such uniform choice in their quantifiers.

Under this hypothesis there is one test order $a$ giving `U.JetEstimate`
from `RealTraceExtension`. If $0<\delta\le 1$ bounds the discriminant from
below on both supports, the spectral derivative difference is bounded by
$c\delta^{-d}R$, where $R$ bounds the differences of all test derivatives
through order $a$. All derivatives are over the reals.
