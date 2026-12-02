import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeComponents
import Langlands.Correspondence.Laumon.VanishingCyclesAdicProperExchangeReductionStatement
import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeCoefficientChange
import Mathlib.Util.TermReduce

/-!
# Proper exchange of vanishing cycles with `ℓ`-adic coefficients, from arbitrary coefficients

This module proves that the proper exchange of vanishing cycles on strict charts for arbitrary
coefficient rings (`VanishingCyclesProperExchangeStatement`) implies the proper exchange with
integral and rational `ℓ`-adic coefficients (`VanishingCyclesAdicProperExchangeStatement`):
`vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange`, restated as
`vanishingCyclesAdicProperExchangeReduction`, a proof of
`VanishingCyclesAdicProperExchangeReductionStatement`. Its three parts are
proved separately, under the hypotheses of the `ℓ`-adic statement (`R^nr` a discrete valuation
ring, strict charts locally of finite type and quasi-compact over the strict target trait, a
proper `a` with cartesian special-fibre and generic squares):

1. `exists_vanishingTriangle_properExchange_padicIntegers`: at every bounded constructible
   `𝒪_L`-complex `K`, a proper exchange of triangles with all three components invertible. Its
   first two components are invertible by `isIso_properExchange_components_padicIntegers`; the
   triangle exists by the first part of the general statement
   (`exists_vanishingTriangle_properExchange_of_isIso`).
2. `exists_vanishingTriangle_properExchange_padicAlgCl`: the same at every bounded constructible
   `ℚ̄_ℓ`-complex, with `isIso_properExchange_components_padicAlgCl`.
3. `exists_vanishingTriangle_properExchange_ladicCoefficientChange`: a proper exchange `θ` at a
   bounded constructible `𝒪_L`-complex `K` has proper exchanges at the reductions `K ⊗ᴸ 𝒪_L ⧸ ℓⁿ`,
   at `L ⊗ K` and at `ℚ̄_ℓ ⊗ (L ⊗ K)` with corresponding third components, the last with all three
   components invertible. These come from the fourth part of the general statement
   through `hasProperExchangeCoefficientChange_of_isIso` and
   `hasProperExchangeCoefficientChange₂_of_isIso_app`. The direct-image comparisons
   `ρ_a` and `ρ_j` are invertible at every complex for reductions modulo `ℓⁿ`
   (`isIso_derivedUpperStarExtendScalarsPushHom_integersModPow`) and for bounded below complexes
   for `𝒪_L ⟶ L` and `L ⟶ ℚ̄_ℓ`
   (`isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE`,
   `isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE`).
   The first two components of the rational exchange are invertible by
   `isIso_properExchange_components_padicAlgCl_rationalization`.

The statement's hypothesis that the integral complexes are derived complete is not used: a
bounded constructible `𝒪_L`-complex on a noetherian scheme is derived complete. Neither is the
hypothesis that `ℓ` differs from the characteristic of `k`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

section Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] isNoetherian_strictChart isNoetherian_strictChartSpecial
  isNoetherian_traitNearbyModel_total isNoetherian_traitNearbyModel_generic

variable {k : Type u} [Field k] [IsDiscreteValuationRing (endStrictRing k)]
  {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {ι₁ : A₁ →+* endStrictRing k}
  {ι₂ : A₂ →+* endStrictRing k} {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A₁)}
  {f₂ : X₂ ⟶ Spec (.of A₂)}
  [LocallyOfFiniteType (strictChartStructure ι₁ f₁)] [QuasiCompact (strictChartStructure ι₁ f₁)]
  [LocallyOfFiniteType (strictChartStructure ι₂ f₂)] [QuasiCompact (strictChartStructure ι₂ f₂)]
  {a : strictChart ι₁ f₁ ⟶ strictChart ι₂ f₂} [IsProper a]
  {a' : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι₂ f₂}
  {φ : (traitNearbyModel ι₁ f₁).Hom (traitNearbyModel ι₂ f₂) a a'}

set_option maxHeartbeats 400000 in
/-- **Integral proper exchange of vanishing cycles**: for a proper morphism of strict charts of
finite type over the strict target with cartesian special and generic squares, every bounded
constructible `𝒪_L`-complex `K` has a proper exchange of triangles all of whose components are
invertible. -/
theorem exists_vanishingTriangle_properExchange_padicIntegers
    (h : VanishingCyclesProperExchangeStatement.{u}) (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (L : FiniteIntermediateField ℓ)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
      (strictChart ι₁ f₁)) K) :
    ∃ θ : chartVanishingTriangle (Profinite.padicIntegersRingObj ℓ L.1) f₂
        (R((a)_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧).obj K) ⟶
        (R((a')_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).mapTriangle.obj (chartVanishingTriangle
            (Profinite.padicIntegersRingObj ℓ L.1) f₁ K),
      θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction
          (Profinite.padicIntegersRingObj ℓ L.1) a)
          (derivedUpperStarLowerStarAdjunction (Profinite.padicIntegersRingObj ℓ L.1) a')
          (pullbackSquareComparison (Profinite.padicIntegersRingObj ℓ L.1) hi.toCommSq).hom).app K
              ∧
        θ.hom₂ = (φ.pushforwardExchange (Profinite.padicIntegersRingObj ℓ L.1)).app K ∧
        IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  have components := isIso_properExchange_components_padicIntegers ℓ hφ hi hε L K hK
  have H := exists_vanishingTriangle_properExchange_of_isIso
    (Profinite.padicIntegersRingObj ℓ L.1) h φ hφ hi.toCommSq K (by cast_proofs components.1)
    (by cast_proofs components.2)
  cast_proofs H

set_option maxHeartbeats 400000 in
/-- **Rational proper exchange of vanishing cycles**: under the hypotheses of
`exists_vanishingTriangle_properExchange_padicIntegers`, every bounded constructible
`ℚ̄_ℓ`-complex `K` has a proper exchange of triangles all of whose components are invertible. -/
theorem exists_vanishingTriangle_properExchange_padicAlgCl
    (h : VanishingCyclesProperExchangeStatement.{u}) (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (strictChart ι₁ f₁)) K) :
    ∃ θ : chartVanishingTriangle (Profinite.padicAlgClRingObj ℓ) f₂
        (R((a)_*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K) ⟶
        (R((a')_*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapTriangle.obj (chartVanishingTriangle
            (Profinite.padicAlgClRingObj ℓ) f₁ K),
      θ.hom₁ = (mateEquiv (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a)
          (derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) a')
          (pullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) hi.toCommSq).hom).app K ∧
        θ.hom₂ = (φ.pushforwardExchange (Profinite.padicAlgClRingObj ℓ)).app K ∧
        IsIso θ.hom₁ ∧ IsIso θ.hom₂ ∧ IsIso θ.hom₃ := by
  have components := isIso_properExchange_components_padicAlgCl ℓ hφ hi hε K hK
  have H := exists_vanishingTriangle_properExchange_of_isIso
    (Profinite.padicAlgClRingObj ℓ) h φ hφ hi.toCommSq K (by cast_proofs components.1)
    (by cast_proofs components.2)
  cast_proofs H

set_option maxHeartbeats 400000 in
/-- **Changes of coefficients of the integral proper exchange**: under the hypotheses of
`exists_vanishingTriangle_properExchange_padicIntegers`, every proper exchange of triangles `θ`
of a bounded constructible `𝒪_L`-complex `K` has, for the coefficient comparisons of two systems
of maps `S₁`, `S₂` on the charts, proper exchanges of triangles at the reductions `K/ℓⁿ`, at
`L ⊗ K` and at `ℚ̄_ℓ ⊗ K` whose third components correspond to those of `θ` and of the one at
`L ⊗ K`; all components of the last one are invertible. -/
theorem exists_vanishingTriangle_properExchange_ladicCoefficientChange
    (h : VanishingCyclesProperExchangeStatement.{u}) (hφ : φ.total = a)
    (hi : IsPullback (traitNearbyModel ι₁ f₁).i a' a (traitNearbyModel ι₂ f₂).i)
    (hε : IsPullback (traitNearbyModel ι₁ f₁).ε φ.generic a (traitNearbyModel ι₂ f₂).ε)
    (S₁ : VanishingCyclesMaps ι₁ f₁) (S₂ : VanishingCyclesMaps ι₂ f₂)
    (hS₁ : S₁.IsSystem) (hS₂ : S₂.IsSystem) (L : FiniteIntermediateField ℓ)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology
      (strictChart ι₁ f₁)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1) (strictChart ι₁ f₁))))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ L.1)
      (strictChart ι₁ f₁)) K)
    (θ : chartVanishingTriangle (Profinite.padicIntegersRingObj ℓ L.1) f₂
        (R((a)_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧).obj K) ⟶
        (R((a')_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).mapTriangle.obj (chartVanishingTriangle
            (Profinite.padicIntegersRingObj ℓ L.1) f₁ K))
    (hθ : IsVanishingCyclesProperExchange (Profinite.padicIntegersRingObj ℓ L.1) φ hi.toCommSq K
      θ) :
    (∀ n : ℕ, delta% HasProperExchangeCoefficientChange
      (Λ := Profinite.padicIntegersRingObj ℓ L.1)
      (Λ' := Profinite.integersModPowRingObj ℓ L.1 n)
      (a := a) (a' := a') (K := K) φ hi.toCommSq S₁ S₂ θ
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n)) ∧
    delta% HasProperExchangeCoefficientChange₂
      (Λ := Profinite.padicIntegersRingObj ℓ L.1)
      (Λ' := Profinite.continuousMapRingObj L.1) (Λ'' := Profinite.padicAlgClRingObj ℓ)
      (a := a) (a' := a') (K := K) φ hi.toCommSq S₁ S₂ θ
      (padicIntegersRingObjToContinuousMapRingObj ℓ L)
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) := by
  let n₀ := hK.1.1.choose
  have : K.IsGE n₀ := hK.1.1.choose_spec
  constructor
  · intro n
    have ha := isIso_derivedUpperStarExtendScalarsPushHom_integersModPow ℓ L.1 n a
    have hj := isIso_derivedUpperStarExtendScalarsPushHom_integersModPow ℓ L.1 n
      (traitNearbyModel ι₂ f₂).j
    have H := hasProperExchangeCoefficientChange_of_isIso (Profinite.padicIntegersRingObj ℓ L.1) h
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ L.1 n) φ hφ hi.toCommSq S₁ S₂ hS₁ hS₂ K θ
      (by cast_proofs hθ) (by cast_proofs ha) (by cast_proofs hj)
    unfold HasProperExchangeCoefficientChange at H
    cast_proofs H
  · have := isGE_genericPullPush (Profinite.padicIntegersRingObj ℓ L.1) a K n₀
    have := isGE_leftDerivedFunctor_extendScalars_obj
      (padicIntegersRingObjToContinuousMapRingObj ℓ L) K n₀
    have := isGE_genericPullPush (Profinite.continuousMapRingObj L.1) a
      ((L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ L)
        (strictChart ι₁ f₁)))).obj K) n₀
    have hα₁ := isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE ℓ L a K n₀
    have hαj := isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegers_of_isGE ℓ L
      (traitNearbyModel ι₂ f₂).j
      ((L(((traitNearbyModel ι₂ f₂).ε)^*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).obj
        ((R((a)_*⟦Profinite.padicIntegersRingObj ℓ L.1⟧)).obj K)) n₀
    have hβ₁ := isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE
      ℓ L a ((L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ L)
        (strictChart ι₁ f₁)))).obj K) n₀
    have hβj := isIso_derivedUpperStarExtendScalarsPushHom_app_padicSubfieldRingObjToPadicAlgCl_of_isGE
      ℓ L (traitNearbyModel ι₂ f₂).j
      ((L(((traitNearbyModel ι₂ f₂).ε)^*⟦Profinite.continuousMapRingObj L.1⟧)).obj
        ((R((a)_*⟦Profinite.continuousMapRingObj L.1⟧)).obj
          ((L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ L)
            (strictChart ι₁ f₁)))).obj K))) n₀
    have hiso := isIso_properExchange_components_padicAlgCl_rationalization ℓ hφ hi hε L K hK
      (Iso.refl _)
    have H := hasProperExchangeCoefficientChange₂_of_isIso_app
      (Profinite.padicIntegersRingObj ℓ L.1) h (padicIntegersRingObjToContinuousMapRingObj ℓ L)
      (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ L) φ hφ hi.toCommSq S₁ S₂ hS₁ hS₂ K θ
      (by cast_proofs hθ) (by cast_proofs hα₁) (by cast_proofs hαj) (by cast_proofs hβ₁)
      (by cast_proofs hβj) (by cast_proofs hiso)
    unfold HasProperExchangeCoefficientChange₂ at H
    cast_proofs H

end Adic

set_option maxHeartbeats 400000 in
/-- **Proper exchange of vanishing cycles with integral and rational `ℓ`-adic coefficients**
(`VanishingCyclesAdicProperExchangeStatement`), from the proper exchange of vanishing cycles with
arbitrary coefficients (`VanishingCyclesProperExchangeStatement`):
`exists_vanishingTriangle_properExchange_padicIntegers`,
`exists_vanishingTriangle_properExchange_padicAlgCl` and
`exists_vanishingTriangle_properExchange_ladicCoefficientChange`. -/
theorem vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange
    (h : VanishingCyclesProperExchangeStatement.{u}) :
    VanishingCyclesAdicProperExchangeStatement.{u} := by
  intro ℓ _ k _ _ _ A₁ A₂ _ _ ι₁ ι₂ X₁ X₂ f₁ f₂ _ _ _ _ a _ a' φ hφ hi hε
  refine ⟨fun L K _ hK ↦ ?_, fun K hK ↦ ?_, fun S₁ S₂ hS₁ hS₂ L K _ hK θ hθ ↦ ?_⟩
  · have H := exists_vanishingTriangle_properExchange_padicIntegers ℓ h hφ hi hε L K
      (by cast_proofs hK)
    cast_proofs H
  · have H := exists_vanishingTriangle_properExchange_padicAlgCl ℓ h hφ hi hε K
      (by cast_proofs hK)
    cast_proofs H
  · have H := exists_vanishingTriangle_properExchange_ladicCoefficientChange ℓ h hφ hi hε
      S₁ S₂ hS₁ hS₂ L K (by cast_proofs hK) θ (by cast_proofs hθ)
    -- the reductions modulo `ℓⁿ` one `n` at a time, so that the differing proofs are closed
    constructor
    · intro n
      have Hn := H.1 n
      cast_proofs Hn
    · have H₂ := H.2
      cast_proofs H₂

/-- **The reduction of the `ℓ`-adic proper exchange of vanishing cycles to arbitrary coefficients**
(`VanishingCyclesAdicProperExchangeReductionStatement`):
`vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange`. -/
theorem vanishingCyclesAdicProperExchangeReduction :
    VanishingCyclesAdicProperExchangeReductionStatement.{u} :=
  vanishingCyclesAdicProperExchange_of_vanishingCyclesProperExchange

end Langlands.Henniart.Laumon
