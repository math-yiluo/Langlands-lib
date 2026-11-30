# Nearby cycles on the strict charts commute with reduction of coefficients

`Langlands.Henniart.Laumon.nearbyCyclesReduction` proves `NearbyCyclesReductionStatement`
([statement](NearbyCycleCoefficients.md)). Let `E` be a subfield of `ℚ̄_ℓ`, let
`f : X ⟶ Spec A` be a chart with base map `ι : A →+* endStrictRing k`, and let `B` be a complex
on `X` with `𝒪_E`-coefficients. The theorem states two things:

1. For every `n`, the coefficient comparison `nearbyCyclesCoefficientMap` along
   `Profinite.padicIntegersRingObjToIntegersModPow ℓ E n : 𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` is an isomorphism
   at `B`.
2. If `E` is finite over `ℚ_ℓ` and `B` is bounded below (`B.IsGE d`), the comparison along
   `Profinite.padicIntegersRingObjToResidueField ℓ E : 𝒪_E ⟶ 𝔽_E` is an isomorphism at `B`.

## Proof

Both parts start with `isIso_nearbyCyclesCoefficientMap_of_isIso`
(`Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon`). It reduces each part to the
invertibility of the direct-image comparison `derivedUpperStarExtendScalarsPushHom a j` at
`Lε*(B^nr)`, where `j` is the generic inclusion of `traitNearbyModel ι f`.

1. For `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, the comparison `derivedUpperStarExtendScalarsPushHom a j` is invertible
   as a natural transformation, by
   `AlgebraicGeometry.ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_integersModPow`
   (`Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`). That theorem identifies the
   comparison with the weil-conjectures map `derivedLowerStarIntegersModPowReduction` and applies
   `isIso_derivedLowerStarIntegersModPowReduction`. Its component at `Lε*(B^nr)` is then invertible
   by instance search.
2. For `𝒪_E ⟶ 𝔽_E`, the input `Lε*(B^nr)` is bounded below by
   `isGE_traitNearbyModel_input`. The comparison is invertible at bounded below complexes, for
   every morphism of schemes, by the weil-conjectures theorem
   `AlgebraicGeometry.ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`
   (`SixFunctors.ProEtale.ModuleObject.PushResidueFinal`), applied to `j`.

## Sources

The section "Statements" of `NearbyCycleCoefficients.md` discusses the sources of the statement.
The classical formalism of nearby and vanishing cycles is SGA 7 XIII, (2.1.1), pp. 98–99, for
bounded below étale complexes with torsion coefficients prime to the residue characteristic.
Their finite-level constructibility is SGA 4½, *Th. finitude*, Théorème 3.2, p. 244, under the
coefficient hypothesis of p. 233. In Laumon (1987), (2.4.2), p. 162, `ℚ̄_ℓ`-vanishing cycles of
local Fourier kernels are formed after SGA 7 XIII, (2.1.1). Proposition (2.4.2.2), p. 163,
shows that they are concentrated on the special fibre and have nonzero cohomology only in degree
1. As the statement module explains, such `ℓ`-adic cycles are formed from torsion nearby cycles,
and comparison with reduction of coefficients connects the two levels.

The comparison proved here is broader than these classical statements. It concerns the
condensed pro-étale nearby cycles of the strict charts, and the Lean proof does not follow a
classical argument. The pullback comparisons are invertible for every coefficient change. The
remaining direct-image comparison along `j` is invertible by weil-conjectures theorems:
`isIso_derivedLowerStarIntegersModPowReduction` covers `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` for every morphism of
schemes and every complex, and `isIso_derivedUpperStarExtendScalarsPushHom_residueField_app`
covers `𝒪_E ⟶ 𝔽_E` for every morphism of schemes and bounded below complexes.

`#print axioms Langlands.Henniart.Laumon.nearbyCyclesReduction` reports
`[propext, Classical.choice, Quot.sound]`.
