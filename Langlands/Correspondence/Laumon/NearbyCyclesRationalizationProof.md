# Nearby cycles on the strict charts commute with rationalization of coefficients

`Langlands.Henniart.Laumon.nearbyCyclesRationalization` proves
`NearbyCyclesRationalizationStatement` ([statement](NearbyCycleCoefficients.md)). Let `L` be a
finite extension of `ℚ_ℓ` in `ℚ̄_ℓ` (`PadicAlgCl.FiniteIntermediateField ℓ`), and let
`f : X ⟶ Spec A` be a chart with base map `ι : A →+* endStrictRing k`. The theorem states two
things:

1. For every bounded below complex `B` on `X` with `𝒪_L`-coefficients, the coefficient
   comparison `nearbyCyclesCoefficientMap` along
   `padicIntegersRingObjToContinuousMapRingObj ℓ L : 𝒪_L ⟶ L` is an isomorphism at `B`.
2. For every bounded below complex `B` on `X` with `L`-coefficients, the comparison along
   `Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L : L ⟶ ℚ̄_ℓ` is an isomorphism at `B`.

## Proof

The module proves each part as a theorem of its own:
`isIso_nearbyCyclesCoefficientMap_padicIntegersRingObjToContinuousMapRingObj` and
`isIso_nearbyCyclesCoefficientMap_padicSubfieldRingObjToPadicAlgCl`. The final theorem pairs
them. With both parts in one proof, the kernel check exceeds the heartbeat limit.

Each part starts with `isIso_nearbyCyclesCoefficientMap_of_isIso`
(`Langlands.Correspondence.Laumon.NearbyCycleCoefficientsCommon`). It reduces the claim to the
invertibility of `derivedUpperStarExtendScalarsPushHom a j` at `Lε*(B^nr)`, where `j` is the
generic inclusion of `traitNearbyModel ι f`. The input `Lε*(B^nr)` is bounded below by
`isGE_traitNearbyModel_input`. The same module shows that `j` is affine, hence quasi-compact and
quasi-separated. The direct-image comparison is then invertible at the input by
`AlgebraicGeometry.ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE`
for part 1, and by
`isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE` for
part 2 (`Langlands.Correspondence.Laumon.ExtendScalarsPushComparison`). These theorems transport
the weil-conjectures theorems `isIso_derivedPushHom_app_padicIntegers_of_isGE` and
`isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE` from the flat comparison
`derivedPushHom` to `derivedUpperStarExtendScalarsPushHom`. The transport uses the equality
`derivedPushHom_eq_derivedUpperStarExtendScalarsPushHom`, which holds for flat coefficient
changes.

The section "Statements" of `NearbyCycleCoefficients.md` suggests a different identification of
the two comparisons, through `derivedPullIso_eq_leftDerivedFunctorCompNatIso`. The Lean proof does
not use it. It compares the two pullback isomorphisms by the uniqueness of mates under the
adjunctions `T_a ⊣ Res`, as described on the page of `ExtendScalarsPushComparison`.

## Sources

The section "Statements" of `NearbyCycleCoefficients.md` discusses the sources of the statement.
In Laumon (1987), (2.4.2), p. 162, three `ℚ̄_ℓ`-vanishing-cycle complexes `RΦ_{η'}` of local
Fourier kernels are formed relative to the projection `pr' : T ×_k T' ⟶ T'`, following SGA 7 XIII,
(2.1.1). Proposition (2.4.2.2), p. 163, shows that these three complexes are concentrated on
`t ×_k η'` and have nonzero cohomology only in degree 1. By (2.5.2), p. 165, the local Fourier
transforms formed from them commute with an extension `k ⊂ k₁ ⊂ k̄` of the constant field. The
classical formalism of nearby and vanishing cycles is SGA 7 XIII, (2.1.1), pp. 98–99, for bounded
below étale complexes with torsion coefficients prime to the residue characteristic. Their
finite-level constructibility is SGA 4½, *Th. finitude*, Théorème 3.2, p. 244, under the
coefficient hypothesis of p. 233.

The comparison proved here is broader than these classical statements. It concerns the
condensed pro-étale nearby cycles of the strict charts, for every bounded below complex, and
the Lean proof does not follow a classical argument. The pullback comparisons are invertible
for every coefficient change. The remaining direct-image comparison along the affine morphism
`j` is invertible by the weil-conjectures theorems
`isIso_derivedPushHom_app_padicIntegers_of_isGE` and
`isIso_derivedPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`, which hold on bounded below
complexes for quasi-compact quasi-separated morphisms. They apply once `derivedPushHom` is
identified with `derivedUpperStarExtendScalarsPushHom`.

`#print axioms Langlands.Henniart.Laumon.nearbyCyclesRationalization` reports
`[propext, Classical.choice, Quot.sound]`.
