# The Milnor comparison for integral pro-étale cohomology

`IntegralTowerMilnorStatement` concerns a separated finite type scheme `X` over a
separably closed field `Ω` of prime characteristic different from the prime `ℓ`.
For a commutative ring `𝒪`, a field `K` with an `𝒪`-algebra structure and a
`CoefficientPresentation ℓ 𝒪 K` denoted by `P`, take a tower `D` of module objects
over `integralRing P X.base.left` in pro-étale abelian sheaves. The field, ring and
coefficient field live in `Type u` and the abelian sheaves have values in `Ab.{u+1}`.

Write `H i` for `integralPushforwardCohomology P X i` applied to objects in degree
zero. This takes integral sections at the point of the degree `i` cohomology of
derived pushforward. Assume that each successive transition of `D` is an epimorphism
and that each `H j (D n)` has finite underlying set for every natural `j`. Then for
every `i ≥ 0` the canonical map

\[
H^i(\lim_n D_n) \longrightarrow \lim_n H^i(D_n)
\]

is an isomorphism of modules. This is `limit.post D (H i)`, whose composite with
each projection is `H i` applied to the corresponding projection of `D` by
`limit.post_π`. No properness of `X` or surjectivity on cohomology is required.

## Origin

This module states the tower step for the integral comparison of
`Langlands.Geometry.LambdaAdicProperComparisonReduction`. Bhatt and Scholze,
*The pro-étale topology for schemes*, §3.1, Propositions 3.1.9–3.1.10, printed
p. 17 (`bhatt-scholze-2015-proetale-topology`, arXiv:1309.1198v2), give exact
countable products and the derived-limit comparison for towers of abelian
sheaves with surjective transitions on a replete topos. The formulation here
also involves passage to module objects and the Milnor sequence for cohomology,
as in `WeilConjectures.Algebra.Homology.DerivedCategory.Ext.TowerLimitIso`.
In positive degree the preceding finite cohomology groups remove the derived-limit
obstruction. In degree zero the corresponding Hom functor preserves limits.
