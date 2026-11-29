# Compactness of the adelic quotients of the units of a central division algebra

This module proves the Library statement
`Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement` (module
`DivisionAlgebraUnitsCompactQuotientStatement`) as the theorem
`Langlands.Global.divisionAlgebraUnitsCompactQuotient`. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Let `E` be a number field and `A` a finite-dimensional central `E`-algebra in which every
nonzero element is a unit. Let `G = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` be its
unit group scheme, assumed connected reductive. The theorem proves the three compactness
clauses as follows.

## The maximal split torus

Let `RestrictionSplitCentre.canonicalComponent E G` be the Library's chosen split component of
`G`. It is a central split torus and maximal among central split tori
(`RestrictionSplitCentre.isSplitComponent_canonicalComponent`). By
`FiniteAlgebraUnits.isMaximalSplitTorus_of_isSplitComponent` (module
`Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral`), it is also a maximal split
torus of `G`. The reason is that in the unit group of a division algebra every split subtorus is
central. So `G` has a central maximal split torus.

## Clause 1: `G(E) \ G(𝔸_E)¹` is compact

Springer's compactness theorem `AdelicSiegelFactors.centralSplitCompactQuotient` (Springer
1994, Theorem (C)) applies to `G`, `canonicalComponent E G`, its maximality and its
centrality. It gives a compact set of norm-one adelic points that meets every principal left
coset (`HasCompactNormOneRationalCover`). Then `HasCompactNormOneRationalCover.compactSpace`
gives compactness of `NormOneRationalQuotient E G`. The instance `IsAffineHom G.X.hom` that the
theorem needs comes from `isAffineHom_of_isAffine`, because `G.X.left` is affine
(`FiniteAlgebraUnits.groupScheme_isAffine`).

## Clause 2: `A_G G(E) \ G(𝔸_E)` is compact

The split component's torus has a splitting `e : canonicalTorus E G ≅ splitTorus (Spec E) I`
for a finite `I`. The proof takes it from the split-torus part of
`isSplitComponent_canonicalComponent`. Character restriction to the split component is
injective (`RestrictionSplitCentre.canonical_characterRestrict_injective`, applied to the
Library theorem `centralSplitTorusCharacter` and connected reductivity). It has finite-index
range (`RestrictionSplitCentre.canonical_finiteIndex`). With
`RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup`, these data give the homeomorphism
`RestrictionSplitCentre.normOneQuotientHomeomorph` from `NormOneRationalQuotient E G` onto
`RestrictionSplitCentre.CanonicalQuotient E G`. Clause 1 then gives compactness
(`Homeomorph.compactSpace`).

## Clause 3: the positive-torus quotients are compact

Let `i : T ⟶ G` be central, with injective character restriction of finite-index range and a
splitting `e : T ≅ splitTorus (Spec E) I`. Then
`PositiveRealTorus.positiveQuotientHomeomorph E G T i hi I e hc` is a homeomorphism from
`NormOneRationalQuotient E G` onto `PositiveRationalQuotient E G T i`. Clause 1 gives
compactness (`Homeomorph.compactSpace`).

Nontriviality of `A` and the division hypothesis enter only through
`isMaximalSplitTorus_of_isSplitComponent`. That result is used in clause 1, and through clause 1
in clauses 2 and 3. The proof does not use the hypothesis `Algebra.IsCentral E A`.
