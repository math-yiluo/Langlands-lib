# Nonvanishing of continuous fibers

`HasPositiveBoxBound q η ρ` asks for a compact open source set $S$, a
neighborhood $J$ of a given target point, and $c>0$ such that
$$
 c\,ρ(T) \le η(S\cap q^{-1}(T))
$$
for every compact open $T\subseteq J$, using real measures. The data may
depend on the target point. The bound passes to homeomorphic source
coordinates and positive finite rescalings of the source measure.

For continuous $q$ and `HasContinuousFiberDensity`, this rules out a zero
fiber when the target is locally compact, totally disconnected and Hausdorff
and $ρ$ is finite on compacts and positive on nonempty opens. Indeed the
continuous density for the indicator of $S$ would vanish at the point, hence
be below $c/2$ on some compact open neighborhood $T$ inside $J$.
`isRealTestDensity` then contradicts the bound by integration over $T$.

`hasPositiveBoxBound_of_translations` derives the bound for a product source
in locally compact totally disconnected Hausdorff spaces. Assume the first
space is nonempty with measure $η$ positive on opens and finite on compacts.
Use additive Haar measures $μ,ρ$ on the second and target spaces, both
second countable abelian groups. For almost every first coordinate, suppose
there is a continuous choice of second-coordinate translations lifting all
target translations. Take nonempty compact open sets $K,V$ in the two factors
and a compact open neighborhood $J$ of the target point. For the compact set
$W=J-q(K\times V)$, `exists_positive_translationLocus` gives a positive part
$G$ of $K$ with lifts in one compact set $C$. Enclose $C+V$ in a compact
open set $U$. Applying `translationLocus_bound` to $S=K\times U$ gives
the desired estimate with $c=μ(V)η(G)/(ρ(W)+1)$. The extra one keeps the
denominator positive.
