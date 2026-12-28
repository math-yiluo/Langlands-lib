# Volumes from the twisted centralizer

`FiberFrameStatement` uses the descent setting of `FiberChartStatement`.
The locally compact totally disconnected groups $G,H$ carry two-sided
Haar measures $\mu,\nu$ with $\mu$ inversion invariant. The group $H$
is second countable. Its closed embedding $\iota$ into $G$ is fixed by
the continuous automorphism $\theta$ of $G$. Assume `TwistedFibers` for
$P$ on $V$ with nonzero factor $\delta$ and $\int_G u\,d\mu=1$.

Over a proper nontrivially normed ultrametric field $F$ of characteristic
zero, let $X$ be a locally compact Hausdorff $F$-module with continuous
scalar maps for fixed scalars and a continuous $H$-action commuting with
them. Into a complete finite-dimensional normed $F$-algebra take an
injective continuous map $i$ from $X$ sending zero to zero and an injective
monoid map $\rho$ from $H$. The action on $X$ becomes conjugation by
$\rho$. A chart $e$ with target in $V$ realizes $\rho(e(v))=\exp(i(v))$
on its source containing zero.

There is a common open neighborhood $U$ of zero in the chart source.
Suppose $t\in F^\times$, $tx\in U$, the orbit of $tx$ is closed, and
$j^{-1}y\theta(j)=\iota(e(tx))$. Take a two-sided Haar measure $m$ on
the twisted centralizer $Z_y$ and a compatible quotient measure $q$ for
$\mu$. For any weight there is an orbital term $R$ at $x$ of that weight
such that the twisted orbital integral at $y$ with measure $q$ of
`tensorLift` applied to $\phi(t^{-1}\cdot)$ equals
$\delta^{-1} R.\mathrm{integral}(\phi)$ whenever the dilated test is
supported in $U$. For any frame map $C:B\to X$, measure $db$ and
complex $r$, `R.FrameMass e C db r` is equivalent to
$$
m\{z\in Z_y : j^{-1}zj\in\iota(e(C(S)))\}=r\,db(S)
$$
for every compact open $S$ inside some neighborhood of zero in $B$.
The equality uses real volumes cast to complex numbers, as in `FrameMass`.
For twisted classes missing $\iota(e(U))$, all lifted tests from $U$
have zero twisted orbital integral for any quotient measure.

This internal refinement of orbital descent tracks the stabilizer measure
through conjugation, the fixed group chart and scalar dilation. Uniqueness
of the Haar measure compatible with a fixed quotient gives the converse
volume criterion.
