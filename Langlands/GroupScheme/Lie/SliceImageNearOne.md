# Open image of a Lie slice under translates near the identity

Let $k$ be a complete nontrivially normed field and $G$ a smooth affine
group scheme over $k$. Let $\rho\colon G\to GL_d$ be a matrix
representation, $B\in k^{d\times e}$ a matrix and $t_0\in k^e$. Suppose
the slice is **transversal** at $t_0$: every $v\in k^d$ can be written as
$$v=\rho(\xi)\,(Bt_0)+Bt'$$
for a Lie element $\xi$ of $G$ and some $t'\in k^e$, where $\rho(\xi)$ is
the tangent matrix `ρ.tangentMatrix k ξ`.

`Langlands.GroupScheme.Lie.exists_open_sliceImage_nhds_of_one_mem` proves
the following. Let $N$ be a neighbourhood of $t_0$ in $k^e$, and let $P$
be a set of $k$-points of $G$ that is open for the affine-chart topology
`schemePointTopology k G.X k` and contains the identity. Then there is an
open set $U\subseteq k^d$ containing $Bt_0$ such that every $v\in U$ is of
the form $\rho(g)(Bt)$ with $g\in G(k)$ (a point of
`G.affinePoints (.of (CommRingCat.of k) k)`), $g\in P$ and $t\in N$. Both
the slice parameter $t$ and the group element $g$ can therefore be kept
close to their values $t_0$ and $1$ at the base point.

This strengthens `Langlands.GroupScheme.Lie.exists_open_sliceImage_nhds`,
which restricts only $t$.

## Proof

The slice morphism
$$f\colon G\times\mathbb A^e\to\mathbb A^d,\qquad (g,t)\mapsto\rho(g)(Bt)$$
is `sliceMap ρ B`. Transversality says that $f$ is surjective on tangent
vectors at the rational point $(1,t_0)$ (`isTangentSurjectiveAt_sliceMap`).
Hence that point lies in the smooth locus $W$ of $f$
(`mem_smoothLocus_of_isTangentSurjectiveAt`). The restriction of $f$ to
$W$ is smooth. By `isOpenMap_smoothSchemePointMap`, composition with it
is an open map on $k$-points for the affine-chart topologies
`schemePointTopology`.

Each $k$-point $q$ of $W$ has two components: a slice coordinate
$\tau(q)\in k^e$, the coordinates of its image under the projection to
$\mathbb A^e$, and a group coordinate $\gamma(q)\in G(k)$, its image under
the projection to $G$. Both maps are continuous. Composition with a
morphism is continuous on points (`schemePointContinuity_proof`), which
gives continuity of $\gamma$ directly. For $\tau$, on the affine scheme
$\mathbb A^e$ each coordinate of a point is the value of a global
function, and these values are continuous in the evaluation topology
(`AlgPoint.continuous_eval`).

Choose an open $N'\subseteq N$ containing $t_0$. The set
$$O=\tau^{-1}(N')\cap\gamma^{-1}(P)$$
is open and contains the lift of $(1,t_0)$ to $W$, since $1\in P$. Its
image under $f|_W$ is open and contains the point with coordinates
$Bt_0$. Pull this image back along the continuous map sending a vector to
the $k$-point of $\mathbb A^d$ with those coordinates; the result is $U$.
A point $q\in O$ over $v\in U$ has components $g=\gamma(q)\in P$ and
$t=\tau(q)\in N$, and `affineCoordinates_sliceMap` gives
$\rho(g)(Bt)=v$.

The argument is the proof of `exists_open_sliceImage_nhds` in
`Langlands.GroupScheme.Lie.LocalizedSliceImage`, with the open set $O$
cut down by the condition $\gamma(q)\in P$. The private auxiliary lemmas
of that module are restated here under the prefix `sliceOne_`.

Over a complete valued field this is the inverse function theorem for
analytic maps (Serre, *Lie Algebras and Lie Groups*, Part II, Chapter III),
here reached through openness of smooth morphisms on points.
