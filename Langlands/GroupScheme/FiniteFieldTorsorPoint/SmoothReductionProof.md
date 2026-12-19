# Passing to the reduced subgroup on geometric points

`Langlands.GroupScheme.GaloisPoint.smoothReduction` proves
`SmoothReductionStatement`. Let $G$ be a commutative group scheme locally
of finite type over a perfect field $k$. Write $N_G$ for the image of
$G^0(\bar k)$ in $G(\bar k)$ under `neutralInclusion k G`. The component
group here is the quotient $G(\bar k)/N_G$.

## Detecting neutral points

The first three lemmas work over any field. For a geometric point
$p\colon \operatorname{Spec}\bar k\to G$, `mem_neutralInclusion_range_iff`
identifies $p\in N_G$ with containment of its topological image in the
connected component of the identity in $|G|$. Indeed,
`IdentityComponent.FiniteType.range_finiteTypeIdentityComponentι` identifies
that component with the image of the open immersion $G^0\to G$.
Factorization implies containment, and given containment,
`FiniteEtaleImage.liftOver` constructs a factorization over $k$.

Suppose $j\colon H\to G$ is a homomorphism of such groups and a closed
immersion surjective on underlying spaces. The resulting surjective
embedding is a homeomorphism. The unit law for $j$ shows that it sends
the identity point to the identity point. Applying continuity to this
homeomorphism and its inverse shows that it identifies the two connected
components of the identities. Thus `mem_neutralInclusion_range_iff_map`
gives $p\in N_H$ if and only if $f(p)\in N_G$, where $f$ is the map on
geometric points.

If $f$ is bijective, `componentGroupEquiv_of_bijective` deduces
$f(N_H)=N_G$ by writing every target point as $f(p)$ and using injectivity
to test membership in the image. `QuotientGroup.congr` then gives the
group isomorphism sending the class of $p$ to the class of $f(p)$.

## The reduction

Take $H=G_{\mathrm{red}}$ and $j$ its inclusion from
`Langlands.GroupScheme.ReducedSubgroup`. The inclusion is a closed
immersion with full range by `ReducedSubgroup.range_redι`, and
`isCommMonObj_of_mono` gives commutativity by cancellation.
`ReducedSubgroup.smooth_reducedSubgroup` gives smoothness over the perfect
field. The structure morphism of $H$ is locally of finite type and inherits
quasi-compactness when the structure morphism of $G$ is quasi-compact,
since it is the composite with a closed immersion.

Finally, $\operatorname{Spec}\bar k$ is reduced, so `ReducedSubgroup.liftOver`
and `ReducedSubgroup.liftOver_fac` lift every geometric point of $G$ to
$H$. Cancellation through the monomorphism $j$ gives uniqueness. This proves
bijectivity and supplies the last hypothesis of the quotient comparison.
