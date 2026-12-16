# Continuous fibers on compact open sets

`IsFiberChart` records the following comparison data for maps $q,Q:X\to Y$.
The set $U\subset X$ is compact open, $F:X\to X$ is continuous,
$p:Y\to Y$ is a homeomorphism and $QF=pq$ on $U$. For source measures
$\mu,\omega$ and level measures $\rho,\kappa$ the required identities are
$$
F_*(\mu|_U)=m\omega,\qquad p_*\rho=n\kappa
$$
with nonnegative real factors and $m\ne 0$. This permits noninjective $F$.
`postcomp` permits further measure preserving changes of the common
coordinates compatible with the new level map.

Work in Hausdorff spaces with Borel measurable structures, with $q,Q$
continuous and a continuous disintegration $\nu$ of $\mu$ over $\rho$
for $q$. Given a real continuous compactly supported test $f$,
`density` gives a continuous compactly supported density for the
$f$-weighted image of $\omega$ under $Q$. Its value at $p(y)$ is
$$
\frac{n}{m}\int_U f(F(x))\,d\nu_y(x).
$$
Indeed the indicator of $U$ times $f\circ F$ is an admissible test in
`HasContinuousFiberDensity.isRealTestDensity`. Composing its density with
$p^{-1}$ and scaling by $n/m$ gives the assertion by both image identities.

For two such charts with common $Q,\omega,\kappa$, assume $X$ locally compact
and second countable, $\kappa$ finite on compacts and positive on nonempty
open sets, and the two fibers at matching levels finite on compacts.
`map_eq` applies `IsRealTestDensity.unique` to every $f$ and obtains equality
of the scaled image measures $(n/m)F_*(\nu_y|_U)$ at these levels.
`mass_eq` evaluates this equality on a common measurable set and gives
the scaled real masses of its two preimages within the charts.
