import Langlands.CommutativeAlgebra.StrictHenselianFiniteSeparableDvrExtensionStatement
import Langlands.CommutativeAlgebra.FiniteLocalHenselianProof
import Langlands.CommutativeAlgebra.IntegralClosureDvrCenter
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Strict henselianity of a discrete valuation ring of a finite separable extension -/

universe u

open IsLocalRing

namespace Langlands.CommutativeAlgebra

open Stacks.DiscreteValuationRing.Ramification in
/-- A discrete valuation ring `W'` with fraction field a finite separable extension `L'` of the
fraction field of a strictly Henselian discrete valuation ring `W`, dominating `W`, is strictly
Henselian. The integral closure `B` of `W` in `L'` is a local discrete valuation ring, finite
over `W`; its inclusion into `W'` is onto because `W'` dominates `B`. Hence `W'` is finite over
`W` and Henselian (Stacks Tag 04GH), and its residue field, finite over the separably closed
residue field of `W`, is separably closed. -/
theorem strictHenselianFiniteSeparableDvrExtension :
    StrictHenselianFiniteSeparableDvrExtensionStatement.{u} := by
  intro W L _ _ _ _ _ _ _ _ L' _ _ _ _ W' _ _ _ _ _ _ _ _ _ _
  have hDed : IsDedekindDomain (integralClosure W L') := isDedekindDomain_integralClosure W L L'
  have hLoc : IsLocalRing (integralClosure W L') := isLocalRing_integralClosure W L'
  have hFin : Module.Finite W (integralClosure W L') :=
    IsIntegralClosure.finite W L L' (integralClosure W L')
  have hFrac : IsFractionRing (integralClosure W L') L' := isFractionRing_integralClosure W L L'
  have hDvrB : IsDiscreteValuationRing (integralClosure W L') :=
    isDiscreteValuationRing_integralClosure W L L'
  -- `W → L'` is injective and `𝔪_W ≠ 0`.
  have hinj : Function.Injective (algebraMap W L') := by
    rw [IsScalarTower.algebraMap_eq W L L']
    exact (algebraMap L L').injective.comp (IsFractionRing.injective W L)
  have hA : maximalIdeal W ≠ ⊥ := IsDiscreteValuationRing.not_a_field W
  -- The inclusion `φ : B → W'` and the center of `W'` on `B`.
  let φ := IntegralClosureDvrCenter.toRing W W' L'
  have hcenter : IntegralClosureDvrCenter.centerIdeal W W' L' =
      maximalIdeal (integralClosure W L') :=
    IsLocalRing.eq_maximalIdeal (IntegralClosureDvrCenter.centerIdeal_isMaximal hA hinj)
  have hφmax : ∀ b ∈ maximalIdeal (integralClosure W L'), φ b ∈ maximalIdeal W' := by
    intro b hb
    rw [← hcenter, IntegralClosureDvrCenter.centerIdeal_eq_comap, Ideal.mem_comap] at hb
    exact hb
  -- `W'` dominates the valuation ring `B`, so `φ` is surjective.
  have hsurj : Function.Surjective φ := by
    intro z
    set x := algebraMap W' L' z with hx
    rcases ValuationRing.isInteger_or_isInteger (integralClosure W L') x with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨b, IsFractionRing.injective W' L' ?_⟩
      rw [IntegralClosureDvrCenter.algebraMap_toRing]
      exact hb
    · by_cases hx0 : x = 0
      · refine ⟨0, ?_⟩
        rw [map_zero]
        apply IsFractionRing.injective W' L'
        rw [map_zero, ← hx, hx0]
      by_cases hbu : IsUnit b
      · obtain ⟨c, hc⟩ := hbu.exists_right_inv
        refine ⟨c, IsFractionRing.injective W' L' ?_⟩
        rw [IntegralClosureDvrCenter.algebraMap_toRing]
        have h1 : algebraMap (integralClosure W L') L' b *
            algebraMap (integralClosure W L') L' c = 1 := by
          rw [← map_mul, hc, map_one]
        rw [hb] at h1
        have : (algebraMap (integralClosure W L') L' c : L') = x := by
          have := congrArg (x * ·) h1
          simp only [mul_one] at this
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at this
          exact this
        exact this
      · exfalso
        have hbm : b ∈ maximalIdeal (integralClosure W L') := (mem_maximalIdeal b).mpr hbu
        have hφb := hφmax b hbm
        have hunit : φ b * z = 1 := by
          apply IsFractionRing.injective W' L'
          rw [map_mul, IntegralClosureDvrCenter.algebraMap_toRing, map_one, ← hx]
          change algebraMap (integralClosure W L') L' b * x = 1
          rw [hb, inv_mul_cancel₀ hx0]
        exact (mem_maximalIdeal _).mp hφb (IsUnit.of_mul_eq_one _ hunit)
  -- Hence `W'` is finite over `W`.
  let e : integralClosure W L' ≃ₐ[W] W' :=
    AlgEquiv.ofBijective
      { φ with commutes' := fun a => IntegralClosureDvrCenter.toRing_algebraMap a }
      ⟨IntegralClosureDvrCenter.toRing_injective, hsurj⟩
  have hFin' : Module.Finite W W' := Module.Finite.equiv e.toLinearEquiv
  refine ⟨finiteLocalHenselian W W', ?_⟩
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField W)

end Langlands.CommutativeAlgebra
