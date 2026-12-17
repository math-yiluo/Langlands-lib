# Refining prescribed lifts in Galois cohomology

`Langlands.Endoscopy.LocalDuality.zExtensionRefinement` proves
`ZExtensionRefinementStatement`. Let $K$ be a separable closure of any
field $F$, and write $\Gamma=\operatorname{Gal}(K/F)$. For a homomorphism
$f:G\to H$ and z-extensions $p:U\to G$ and $q:V\to H$, suppose the given
classes $x\in H^1(F,U)$ and $y\in H^1(F,V)$ have the same image in
$H^1(F,H)$. Here `SchemeH1` consists of classes admitting locally constant
representatives on $\Gamma$ with values in the respective groups of
$K$-points. The proof constructs a single class over both $x$ and $y$ on

$$W=U\times_{H}V,$$

where $U$ maps to $H$ by $f\circ p$. The construction works for arbitrary
$f$ in every characteristic.

## Making the representatives agree

In `pullbackClasses`, choose a locally constant cocycle $a$ for $x$ and set
$b_\sigma=f(p(a_\sigma))$. The helper `representativeOver` takes a locally
constant cocycle $c$ for $y$. Reading the given equality from $q_*y$ to
$[b]$, `Quotient.exact` gives $h\in H(K)$ with

$$b_\sigma=h^{-1}q(c_\sigma)\sigma(h).$$

Two facts about $V$ allow this equality to be realized on cocycles.

* `extensionSurjective` obtains smoothness of $q$ from
  `IsFppfQuotient.smooth_of_smooth_kernel`. The induced torus is smooth and
  its closed inclusion represents the kernel. Affineness gives the required
  quasi-compactness. The fppf quotient is surjective, so the fibre at $h$ is
  a nonempty smooth $K$-scheme. In `smoothLift`, density of rational points
  over the separably closed field gives a section of that fibre, hence a
  lift $g\in V(K)$ of $h$.
* `pointOrbit` applies `IdentityComponent.exists_finite_fixing_algHoms` to
  the coordinate map of $g$. The coordinate ring is of finite type since
  $V$ is affine and smooth. The subgroup fixing a finite intermediate field
  fixes $g$, by `GaloisPoint.coordinates_conjugate` and injectivity of
  coordinates. This gives a neighbourhood of the identity in the Krull
  topology. For $\tau$ near $\sigma$, the element $\sigma^{-1}\tau$ lies
  in that neighbourhood, so $\tau(g)=\sigma(g)$.

It follows that $d_\sigma=g^{-1}c_\sigma\sigma(g)$ is locally constant.
The middle factors $\sigma(g)\sigma(g)^{-1}$ cancel in
$d_\sigma\sigma(d_\tau)$, giving the cocycle law. The same $g$ witnesses
$[d]=y$ under `TwistedConjugacy.cohomologySetoid`. Equivariance of $q$
gives $q(d_\sigma)=b_\sigma$ for every $\sigma$.

## Pairing and the z-extension structure

`pairCocycles` uses `subgroupIntersection_isPullback` on schemes over $F$
to lift each pair $(a_\sigma,d_\sigma)$ to $W(K)$. Both projections
preserve multiplication and commute with Galois precomposition. They
jointly detect equality, so the two cocycle laws give the cocycle law on
$W$. Intersecting the two neighbourhoods of constancy at each $\sigma$
likewise proves local constancy. The projection identities on cocycles
then give the required equalities of classes.

The final theorem uses the explicit construction from
`Langlands.GroupScheme.ZExtensionMorphismDominationProof`. For projections
$r:W\to U$ and $s:W\to V$, put $e=p\circ r$. The pullback square gives
$q\circ s=f\circ e$. The results in `ZExtensionPullback` give affineness
of $W$ and the closed central kernel of the fppf quotient $e$. This kernel
is the product of the two induced tori, hence induced by
`IsInducedTorus.of_product_iso`. Connected reductivity follows by
`IsConnectedReductive.of_torusKernel`. The first projection $r$ is
surjective with central kernel, so
`HasSimplyConnectedDerivedGroup.of_centralSurjection` transfers simple
connectedness of the derived group from $U$ to $W$. These data make $e$
a z-extension of $G$ with the class constructed above.
