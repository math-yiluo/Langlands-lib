# Dimension and existence of geometric Chevalley ranks

`Langlands.AbelianScheme.chevalleyDimensionFormula` proves
`ChevalleyDimensionFormulaStatement`. For a connected quasi-compact commutative
algebraic group smooth of dimension `d` over an algebraically closed field,
`commutativeChevalley` gives a smooth surjective homomorphism to an abelian
variety with smooth connected affine kernel. The kernel has a single relative
dimension by `smoothConnectedRelativeDimension`. This gives a witness for
`HasAffineDimension`.

For any `IsGeometricChevalleyQuotient` of this group, the quotient morphism
has constant relative dimension `δ` because its source is connected. The
abelian variety is connected by surjectivity, so its structure map has some
constant relative dimension `a`. Pulling the quotient map back along the
identity section gives the kernel, of dimension `δ`. The composite to the
base field has relative dimension `δ + a`. Uniqueness of relative dimension
on a nonempty smooth scheme over the field gives `d = δ + a`. This is the
dimension calculation used in `commutativeChevalleyTateRank`.

## Passing to the identity component

`exists_commutative_identityComponent` applies the smooth relative identity
component theorem to the underlying group. The inclusion is an open immersion,
so cancellation through this monomorphism gives commutativity. This step works
over an arbitrary scheme.

Over an algebraically closed field, `exists_chevalleyRanks` applies the
dimension formula to this open subgroup. It is connected by the field
description of the relative identity component. It is quasi-compact by
`GroupScheme.quasiCompact_of_smooth_connected`, which uses the products of
points of an affine neighbourhood of the identity. The dimension formula
provides a quotient and both dimensions, as required by `HasChevalleyRanks`.

Smoothness survives base change, so `exists_chevalleyRanks_baseChange` gives
the first clause of `ChevalleyRankSemicontinuityStatement`, including for an
ambient group without a quasi-compactness hypothesis. This is the existence
part of the geometric interpretation of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 5.6.3, pp. 100–101. Ngô assumes finite type. The
calculation here uses only the finite type of the fibre identity component.
