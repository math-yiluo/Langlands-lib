import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField
import Langlands.Shimura.Unitary.RealMatrixChart
import Mathlib.RingTheory.Complex

/-! # The finite parity test for local polarization changes -/
noncomputable section

open NumberField Langlands.CentralSimple Langlands.GroupScheme.SU3Root
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)

local notation "T" => D.similitudeSubfieldFixed γ hD
open Langlands.Global CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
variable {p : ℕ} [Fact p.Prime] (L : Type) [Field L] [NumberField L]

namespace VirtualDifferences

open scoped Classical in
/-- The finite obstruction with no scalar adjustments. -/
def FiniteParity (β : VirtualDifferences (D := D) γ p) : Prop :=
  ∃ s : Finset (PrimeToFinitePlace p), (∀ w, w ∉ s → β.away w = 1) ∧
    Even ((∑ w ∈ s, if (β.away w).EvenAt L (FiniteCompletion ℚ w.1) 1 then 0 else 1 : ℕ) +
      (if β.atP.EvenAt L ℚ_[p] 1 then 0 else 1))

end VirtualDifferences

namespace VirtualChange

include hD in
theorem evenAt_one (F : Type) [Field F] [Algebra ℚ F] :
    (1 : VirtualChange (D := D) γ).EvenAt L F 1 := by
  rw [evenAt_iff_norm hD, adjusted_one]
  exact ⟨1, by simp⟩

variable [Algebra.IsQuadraticExtension ℚ L]

theorem not_evenAt_neg [IsCMField L] (ho : Odd (Module.finrank ℚ T)) :
    ¬ (1 : VirtualChange (D := D) γ).EvenAt L ℝ (-1) := by
  rw [evenAt_iff_norm hD, adjusted, fixedUnit_one, mul_one, Units.coe_map]
  rintro ⟨z, hz⟩
  let e : (ℝ ⊗[ℚ] L) ≃ₐ[ℝ] ℂ := FiniteUnitary.realCenterEquiv (algebraMap ℚ ℝ)
  change Algebra.norm ℝ z.val = algebraMap ℚ ℝ (Algebra.norm ℚ (algebraMap ℚ T (-1))) at hz
  rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_complex_apply,
    Algebra.norm_algebraMap, ho.neg_one_pow, map_neg, map_one] at hz
  exact (not_lt.mpr (Complex.normSq_nonneg (e z.val))) (hz.trans_lt (by norm_num))

theorem evenAt_cancel_scalar (he : Even (Module.finrank ℚ T))
    (F : Type) [Field F] [Algebra ℚ F] (b : VirtualChange (D := D) γ) (a : ℚˣ) :
    b.EvenAt L F a ↔ b.EvenAt L F 1 := by
  obtain ⟨k, hk⟩ := he
  rw [evenAt_iff_norm hD, evenAt_iff_norm hD, adjusted, adjusted, map_one, one_mul]
  let u := Units.map (algebraMap F (F ⊗[ℚ] L)).toMonoidHom
    (Units.map (algebraMap ℚ F).toMonoidHom (a ^ k))
  have hu : Algebra.norm F u.val = algebraMap ℚ F (Algebra.norm ℚ (algebraMap ℚ T a.val)) := by
    change Algebra.norm F (algebraMap F (F ⊗[ℚ] L) (algebraMap ℚ F (a.val ^ k))) = _
    rw [Algebra.norm_algebraMap, Module.finrank_baseChange,
      Algebra.IsQuadraticExtension.finrank_eq_two, Algebra.norm_algebraMap, hk, pow_add, map_mul,
      pow_two]
  erw [Units.val_mul, map_mul, map_mul, Units.coe_map, ← hu]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨u⁻¹ * z, ?_⟩
    rw [Units.val_mul, map_mul, hz, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨z, hz⟩
    exact ⟨u * z, by rw [Units.val_mul, map_mul, hz]⟩

end VirtualChange

namespace VirtualDifferences
open VirtualChange

variable [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]

/-- The real scalar can correct arbitrary finite parity precisely in odd degree.
In even degree no local scalar changes the corresponding test. -/
theorem unobstructed_iff (β : VirtualDifferences (D := D) γ p) :
    β.Unobstructed L ↔ Odd (Module.finrank ℚ T) ∨ β.FiniteParity L := by
  classical
  have hr := evenAt_one (γ := γ) hD L ℝ
  constructor
  · rintro ⟨s, a, ap, ar, hs, h⟩
    rcases Nat.even_or_odd (Module.finrank ℚ T) with he | ho
    · right
      refine ⟨s, fun w hw => (hs w hw).1, ?_⟩
      have ha (w) := evenAt_cancel_scalar hD L he (FiniteCompletion ℚ w.1) (β.away w) (a w)
      have hp := evenAt_cancel_scalar hD L he ℚ_[p] β.atP ap
      have har := (evenAt_cancel_scalar hD L he ℝ 1 ar).mpr hr
      simpa only [ha, hp, ite_eq_left har, add_zero] using h
    · exact Or.inl ho
  · rintro (ho | ⟨s, hs, h⟩)
    · let s := β.finite.toFinset
      have hs (w) (hw : w ∉ s) : β.away w = 1 ∧ (1 : ℚˣ) = 1 :=
        ⟨by simpa [s] using hw, rfl⟩
      let m := (∑ w ∈ s, if (β.away w).EvenAt L (FiniteCompletion ℚ w.1) 1 then 0 else 1 : ℕ) +
        (if β.atP.EvenAt L ℚ_[p] 1 then 0 else 1)
      rcases Nat.even_or_odd m with hm | hm
      · refine ⟨s, fun _ => 1, 1, 1, hs, ?_⟩
        rw [ite_eq_left hr, add_zero]
        exact hm
      · refine ⟨s, fun _ => 1, 1, -1, hs, ?_⟩
        rw [ite_eq_right (not_evenAt_neg hD L ho), Nat.even_add_one, Nat.not_even_iff_odd]
        exact hm
    · refine ⟨s, fun _ => 1, 1, 1, fun w hw => ⟨hs w hw, rfl⟩, ?_⟩
      rw [ite_eq_left hr, add_zero]
      exact h

end VirtualDifferences
end Langlands.Shimura.PEL.KottwitzPointCount
