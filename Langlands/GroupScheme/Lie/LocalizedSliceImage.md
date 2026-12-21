# Localized open image of a Lie slice over a complete field

Let $k$ be a complete nontrivially normed field and $G$ a smooth affine
group scheme over $k$. Let $\rho\colon G\to GL_d$ be a matrix
representation, $B\in k^{d\times e}$ a matrix and $t_0\in k^e$. Suppose
the slice is **transversal** at $t_0$: every $v\in k^d$ can be written as
$$v=\rho(\xi)\,(Bt_0)+Bt'$$
for a Lie element $\xi$ of $G$ and some $t'\in k^e$, where $\rho(\xi)$ is
the tangent matrix `ρ.tangentMatrix k ξ`.

`Langlands.GroupScheme.Lie.exists_open_sliceImage_nhds` proves that for
every neighbourhood $N$ of $t_0$ there is an open set $U\subseteq k^d$
containing $Bt_0$ such that every $v\in U$ is of the form
$\rho(g)(Bt)$ with $g\in G(k)$ (a point of
`G.affinePoints (.of (CommRingCat.of k) k)`) and $t\in N$. The slice
parameter $t$ can therefore be kept close to $t_0$.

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

Each $k$-point $q$ of $W$ has a slice coordinate $\tau(q)\in k^e$: the
coordinates of its image under the projection to $\mathbb A^e$. The map
$\tau$ is continuous. Composition with a morphism is continuous on points
(`schemePointContinuity_proof`). On the affine scheme $\mathbb A^e$ each
coordinate of a point is the value of a global function, and these values
are continuous in the evaluation topology (`AlgPoint.continuous_eval`).

Choose an open $N'\subseteq N$ containing $t_0$. The set
$O=\tau^{-1}(N')$ is open and contains the lift of $(1,t_0)$ to $W$, so
its image under $f|_W$ is open and contains the point with coordinates
$Bt_0$. Pull this image back along the continuous map sending a vector to
the $k$-point of $\mathbb A^d$ with those coordinates; the result is $U$.
A point $q\in O$ over $v\in U$ has components $g$ and $t=\tau(q)\in N$, and
`affineCoordinates_sliceMap` gives $\rho(g)(Bt)=v$.

The argument is the proof of the private lemma
`constantCoefficientPoint_mem_open_sliceImage` in
`Langlands.GroupScheme.Lie.OpenTorusLieSlice`. That lemma takes the image
of the whole smooth locus, so its slice parameter is not localized. The
private auxiliary lemmas of that module are restated here under the prefix
`sliceNhds_`. The evaluation formula for points of an affine scheme,
`sliceNhds_affineSchemePointEquiv_apply`, is the same statement as
`Langlands.AlgebraicGeometry.PointTopology.HenselianUnitBall.affineSchemePointEquiv_apply`
in the base-valued case, and is restated to avoid importing that module.

Over a complete valued field this is the inverse function theorem for
analytic maps (Serre, *Lie Algebras and Lie Groups*, Part II, Chapter III),
here reached through openness of smooth morphisms on points.
