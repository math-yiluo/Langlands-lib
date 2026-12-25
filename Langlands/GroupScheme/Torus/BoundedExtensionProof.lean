import Langlands.GroupScheme.Torus.BoundedExtension
import Langlands.CommutativeAlgebra.HenselianSimpleRoots
import StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure

/-! # A common base denominator for bounded sequences -/

universe u

open Stacks.DiscreteValuationRing.Ramification

namespace Langlands.GroupScheme.CharacterAction

variable {K L : Type u} [Field K] [Field L] [Algebra (LaurentSeries K) L]
  [Algebra (PowerSeries K) L] [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [Module.Finite (LaurentSeries K) L]

private theorem bounded_iff_denominator (O : ValuationSubring L)
    (h : ∀ z : L, z ∈ O ↔ IsIntegral (PowerSeries K) z) (x : ℕ → L) :
    x ∈ boundedSequences O ↔ ∃ r : PowerSeries K, r ≠ 0 ∧
      ∀ i, IsIntegral (PowerSeries K) (algebraMap _ L r * x i) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := O.valuation_surjective b
    obtain ⟨r, hr⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors (PowerSeries K)) y (Algebra.IsIntegral.isIntegral (R := LaurentSeries K) y)
    change IsIntegral (PowerSeries K) ((r : PowerSeries K) • y) at hr
    rw [Algebra.smul_def] at hr
    refine ⟨r, nonZeroDivisors.ne_zero r.property, fun i => ?_⟩
    obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).mp (hb i)
    rw [← ha, mul_left_comm]
    exact ((h a).mp a.property).mul hr
  · rintro ⟨r, hr, hx⟩
    have hne : algebraMap (PowerSeries K) L r ≠ 0 := by
      rw [IsScalarTower.algebraMap_eq _ (LaurentSeries K) L, RingHom.comp_apply]
      exact (map_ne_zero _).mpr ((map_ne_zero_iff _
        (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr hr)
    refine ⟨O.valuation (algebraMap (PowerSeries K) L r)⁻¹, fun i => ?_⟩
    apply (O.valuation_le_iff _ _).mpr
    refine ⟨⟨_, (h _).mpr (hx i)⟩, ?_⟩
    change algebraMap _ L r * x i * (algebraMap _ L r)⁻¹ = x i
    rw [mul_comm _ (x i), mul_inv_cancel_right₀ hne]

private theorem laurent_integral (z : LaurentSeries K) :
    z ∈ (Valued.v (R := LaurentSeries K)).valuationSubring ↔ IsIntegral (PowerSeries K) z := by
  change Valued.v z ≤ 1 ↔ _
  rw [LaurentSeries.val_le_one_iff_eq_coe, ← LaurentSeries.coe_algebraMap]
  constructor
  · rintro ⟨r, rfl⟩
    exact isIntegral_algebraMap
  · exact IsIntegrallyClosed.algebraMap_eq_of_integral

/-- Integral closure gives a valuation detecting boundedness over the Laurent field. -/
theorem boundedExtension : BoundedExtensionStatement.{u} := by
  intro K L _ _ _ _ _ _
  let := isDiscreteValuationRing_integralClosure (PowerSeries K) (LaurentSeries K) L
  let := isFractionRing_integralClosure (PowerSeries K) (LaurentSeries K) L
  let O := ValuationSubring.ofSubring (integralClosure (PowerSeries K) L).toSubring (by
    intro x
    rcases ValuationRing.isInteger_or_isInteger (integralClosure (PowerSeries K) L) x with
      ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl (ha ▸ a.property)
    · exact Or.inr (ha ▸ a.property))
  have hO : ∀ z : L, z ∈ O ↔ IsIntegral (PowerSeries K) z := fun _ => Iff.rfl
  have hden := bounded_iff_denominator O hO
  refine ⟨O, ‹IsDiscreteValuationRing (integralClosure (PowerSeries K) L)›, hO, hden, ?_, ?_⟩
  · intro σ x
    rw [hden, hden]
    have comm (τ : L ≃ₐ[LaurentSeries K] L) (r : PowerSeries K) :
        τ (algebraMap _ L r) = algebraMap _ L r := by
      rw [IsScalarTower.algebraMap_eq _ (LaurentSeries K) L, RingHom.comp_apply, τ.commutes]
    constructor
    · rintro ⟨r, hr, hx⟩
      refine ⟨r, hr, fun i => ?_⟩
      simpa only [map_mul, comm, AlgEquiv.symm_apply_apply] using (hx i).map σ.symm
    · rintro ⟨r, hr, hx⟩
      refine ⟨r, hr, fun i => ?_⟩
      simpa only [map_mul, comm] using (hx i).map σ
  · intro x
    rw [hden, bounded_iff_denominator _ laurent_integral]
    simp only [IsScalarTower.algebraMap_eq (PowerSeries K) (LaurentSeries K) L,
      RingHom.comp_apply, ← map_mul, isIntegral_algebraMap_iff]

end Langlands.GroupScheme.CharacterAction
