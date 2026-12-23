# Uniqueness of a normalized root map

`IsNormalizedRootHom.unique` proves uniqueness for the normalization used
in `TitsSection` to express the root homomorphisms in Langlands–Shelstad,
*On the definition of transfer factors*, §2.1. The field has characteristic
zero. The target group scheme is affine. Neither existence of a root map
nor a choice of its opposite is part of this result.

`NormalizedRootHom i α X` collects all additive homomorphisms equivariant
for the character \(α\) under \(i\) with prescribed tangent \(X\).
The uniqueness theorem gives this type a `Subsingleton` instance under
the same assumptions. It can still be empty.

In fact `additiveGroup_hom_ext` only needs a separated target. Two
homomorphisms from the additive line agree if they have the same value at
the dual-number point with coordinate ε. Their agreement subgroup is
closed, hence affine of finite type, and `affineCartierSmooth` makes it
smooth. Its tangent submodule contains the indicated tangent vector.
This vector is nonzero by `PolynomialPoint.vectorTangent_ne_one` and spans
by the linear coordinates `RelativeRoot.vectorLieCoordinates` in dimension
one. The tangent submodule is the range of the differential of the closed
inclusion by `SubgroupFunctor.lie_eq_range`. Surjectivity and connectedness
of the smooth additive line give an isomorphism by
`Lie.isIso_of_surjective_targetMapLinear`. Cancelling this inclusion proves
equality. The normalization on a common root vector gives the required
agreement at ε directly.
