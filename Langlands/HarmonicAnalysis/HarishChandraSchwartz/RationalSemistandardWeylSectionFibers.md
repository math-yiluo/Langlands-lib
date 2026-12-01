# Normalizations of the inducing representatives and their conjugates

This module supplies the quotient Haar normalizations used by the actual
comparisons between fibers of semistandard orbit sections.

## Representatives of a unitary orbit

For a base object `π` with a normalization `D` of its dynamic presentation,
`dynamicInducing_isIrreducible` and `dynamicInducing_squareIntegrable` show that
the dynamic presentation of every actual representative of the unitary orbit of
`π` is irreducible and square-integrable modulo the same split center, for the
same quotient measure. A representative differs from `π` by a unitary
unramified twist up to isomorphism, and the twist does not change the absolute
values of matrix coefficients. `representativeNormalization` packages this as a
`LeviNormalization` with the split quotient and measure of `D`.

`hasSourceNormalization_normalizationAt` derives the source normalization
`HasSourceNormalization` of every representation normalized with the split
quotient and measure of `D`, from the intrinsic source normalization
`HasIntrinsicSourceNormalization`. The cocharacter `r.hom` is by definition the
composite of `r.cocharacter` with the torus inclusion.

## Pullbacks along Levi isomorphisms

For a topological group isomorphism `e` between dynamic Levi subgroups,
`pullbackNormalization` normalizes the pulled-back representation. Its center
is the preimage of the split center. Its quotient measure is the pullback of the
original measure along the induced quotient isomorphism
(`centralSubgroupPullbackMeasure`). The split-center condition for the preimage
is a hypothesis. Square-integrability and irreducibility transfer through
`smoothPullback_squareIntegrable` and `smoothPullback_isIrreducible`. These two
lemmas are stated for arbitrary topological groups and then applied to the Levi
subgroups.

`pullbackNormalization_compatible` states that the induced quotient
isomorphism carries the pulled-back measure back to the original measure.
`leviNormalization_eq_of_map` shows that a normalization is determined by the
image of its center and the image of its quotient measure. The quotient
measurable structure is the Borel one, and a measurable embedding gives an
injective map on measures.

## Conjugate normalization

For a rational point `g`, `isActualSplitCenter_conjugate` identifies the
preimage of an actual split center under inverse Levi conjugation with an actual
split center for `χ ≫ Int(g)`. The point `x` lies in the preimage exactly when
`g⁻¹ x g` is the image of the split component, and the conjugated split
component is obtained by composing with `parameterConjugationIso`.
`conjugateNormalization` is `pullbackNormalization` along the inverse of
`leviConjugation χ g`. The underlying representation is
`conjugateRepresentation χ g B`.

For a point `k` of a compact open subgroup `K`,
`compatibleHaar_conjugateNormalization` proves `CompatibleHaar` for the
conjugate normalization. `eq_conjugateNormalization_of_compatibleHaar` proves
that every normalization of the conjugate representation compatible with the
source normalization is the conjugate normalization.

`isInvInvariant_map_continuousMulEquiv` shows that the image of an
inversion-invariant measure under a topological group isomorphism is
inversion-invariant. It is used for the pulled-back quotient measure.

These are internal constructions. The square-integrability, irreducibility and
measure transfers are the Library results `isSquareIntegrableModCentralSubgroup_pullback`,
`isIrreducible_comp_continuousMulEquiv_iff`, `centralSubgroupPullbackMeasure_map`
and `isSquareIntegrableModCentralSubgroup_unitaryTwist`.

The [semistandard character measure module](RationalSemistandardCharacterMeasure.md) supplies `isInvInvariant_map_continuousMulEquiv` for the quotient Haar comparison.
