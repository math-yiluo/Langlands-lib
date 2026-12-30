# Separating orbits on an invariant open set

`OrbitSeparationStatement` concerns a locally compact, σ-compact nonarchimedean
group $G$ acting continuously on a nonempty second countable, totally
disconnected, locally compact Hausdorff space $X$. Suppose each orbit is
locally closed. There is a nonempty invariant open subset $V$ and a continuous
invariant map from $V$ into a product of copies of the discrete two-point
space whose nonempty fibers are individual orbits.

This is an auxiliary result for localization of distributions. The point of
working on an open subset is that one can apply the same assertion afresh
on a nonempty invariant closed subset. No finiteness of the set of orbits
is required. The proof `orbitSeparation` combines the open mapping theorem
for transitive actions with Baire category, as follows.

Choose a compact open subgroup $K$ by `Langlands.compactOpenSubgroupBasis`.
For a clopen $B$ let

$$
 C_B = \{x\in B \mid \forall g\in G,\ gx\in B \implies gx\in Kx\}.
$$

For fixed $g$ the condition $gx\in Kx$ is closed, by projecting the closed
set $kx=gx$ in $X\times K$ along the compact factor. Thus $C_B$ is closed.
For each $x$, the subspace $Gx$ is locally compact by local closedness.
`isOpenMap_smul_of_sigmaCompact` makes $Kx$ a neighborhood of $x$ in
$Gx$. Taking $B$ from a countable clopen basis and small enough around $x$
gives $x\in C_B$. By Baire category some $W=\operatorname{int}(C_B)$
is nonempty. Two points of $W$ in the same $G$-orbit are in the same
$K$-orbit.

Set $V=GW$. For each compact open $A\subseteq W$, the saturation $GA$
is open, and its relative complement in $V$ is $G(W\setminus K^{-1}A)$.
Indeed an orbit meeting $W$ and $A$ can reach $A$ from any of its points in
$W$ using an element of $K$. Since $K^{-1}A$ is compact, the complement
is open. Take the Boolean indicators of these relatively clopen saturations
as the coordinates of the map. To separate distinct orbits meeting $W$ at
$z,t$, take a compact open neighborhood of $z$ in $W\setminus Kt$ using
`Langlands.HarmonicAnalysis.exists_compact_clopen`. Its saturation contains
$z$ and misses $t$ by the same property of $W$.
