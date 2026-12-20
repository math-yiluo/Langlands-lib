import Langlands.Endoscopy.EllipticSL2.Local
import Mathlib.Tactic.LinearCombination

/-! # The regular elliptic factor of SL₂ in trace coordinates -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- Matching with a strongly regular element of the elliptic torus in matrix coordinates. -/
def Matches (z : Torus d) (δ : SL(2, F)) : Prop :=
  z.val.val.im ≠ 0 ∧ δ.val.trace = (embed d z).val.trace

theorem trace_embed (z : Torus d) : (embed d z).val.trace = 2 * z.val.val.re := by
  rw [Matrix.trace_fin_two, two_mul]
  rfl

theorem norm_one (z : Torus d) : z.val.val.norm = 1 := by
  rw [← norm_eq]
  exact congrArg Units.val (show Units.map (Algebra.norm F (S := Extension d)) z.val = 1 from
    z.property)

theorem torus_inv_val (z : Torus d) : (z⁻¹).val.val = star z.val.val := by
  apply z.val.isUnit.mul_right_inj.mp
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, norm_one, map_one]
  exact z.val.mul_inv

theorem matches_inv_iff (z : Torus d) (δ : SL(2, F)) : Matches z⁻¹ δ ↔ Matches z δ := by
  rw [Matches, Matches, trace_embed, trace_embed, torus_inv_val]
  simp

theorem Matches.trace_sq_sub_four {z : Torus d} {δ : SL(2, F)} (h : Matches z δ) :
    δ.val.trace ^ 2 - 4 = 4 * d * z.val.val.im ^ 2 := by
  rw [h.2, trace_embed]
  have e := norm_one z
  rw [QuadraticAlgebra.norm_def] at e
  linear_combination 4 * e

variable [Fact (¬ IsSquare d)]

open Classical in
/-- The quadratic norm sign, extended by zero. -/
def normWeight (d : F) [Fact (¬ IsSquare d)] (x : F) : ℂ :=
  if h : x ≠ 0 then normSign (Extension d) (Units.mk0 x h) else 0

@[simp] theorem normWeight_unit (u : Fˣ) : normWeight d (u : F) = normSign (Extension d) u := by
  rw [normWeight, dite_eq_left u.ne_zero, show Units.mk0 (u : F) u.ne_zero = u from Units.ext rfl]

@[simp] theorem normWeight_zero : normWeight d 0 = 0 := by simp [normWeight]

@[simp] theorem normWeight_one : normWeight d 1 = 1 := by
  simpa [normSign] using (normWeight_unit (d := d) (1 : Fˣ))

theorem normWeight_sq {x : F} (hx : x ≠ 0) : normWeight d x ^ 2 = 1 := by
  rw [normWeight, dite_eq_left hx, normSign]
  split <;> norm_num

theorem normWeight_mul (hl : LocalClasses d) (x y : F) :
    normWeight d (x * y) = normWeight d x * normWeight d y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨e, he⟩ := hl.1
  rw [normWeight, dite_eq_left (mul_ne_zero hx hy), normWeight, dite_eq_left hx, normWeight, dite_eq_left hy,
    ← he, ← he, ← he]
  rw [show Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl]
  rw [QuotientGroup.mk_mul, map_mul, Units.val_mul, Int.cast_mul]

theorem normWeight_div (hl : LocalClasses d) (x y : F) :
    normWeight d (x / y) = normWeight d x * normWeight d y := by
  by_cases hy : y = 0
  · simp [hy]
  calc
    _ = normWeight d (x / y) * normWeight d y ^ 2 := by rw [normWeight_sq hy, mul_one]
    _ = _ := by rw [sq, ← mul_assoc, ← normWeight_mul hl, div_mul_cancel₀ _ hy]

theorem classSign_eq (z : Torus d) (δ : SL(2, F)) :
    classSign z δ = normWeight d (δ.val 0 1 / z.val.val.im) := rfl

variable (v : AbsoluteValue F ℝ) (L : ℂ)

/-- The square root of the absolute discriminant in ground-field coordinates. -/
def rootFactor (δ : SL(2, F)) : ℂ := Real.sqrt (v (δ.val.trace ^ 2 - 4))

/-- Kaletha's Example 3.37 at the base point, with `L` the chosen λ-factor. -/
def baseFactor (z : Torus d) : ℂ :=
  L * normWeight d z.val.val.im * rootFactor v (embed d z)

open Classical in
/-- The factor on pairs, extended by zero off the regular matching locus. -/
def factor (z : Torus d) (δ : SL(2, F)) : ℂ :=
  if Matches z δ then baseFactor v L z * classSign z δ else 0

/-- The normalization of equation (2.5.1) at the same base point. -/
def lectureFactor (z : Torus d) : ℂ :=
  L * normWeight d (2 * z.val.val.im) * rootFactor v (embed d z)

theorem lectureFactor_eq (hl : LocalClasses d) (z : Torus d) :
    lectureFactor v L z = normWeight d 2 * baseFactor v L z := by
  rw [lectureFactor, baseFactor, normWeight_mul hl]
  ring

theorem factor_eq_entry (hl : LocalClasses d) {z : Torus d} {δ : SL(2, F)} (h : Matches z δ) :
    factor v L z δ = L * normWeight d (δ.val 0 1) * rootFactor v δ := by
  have hr : rootFactor v δ = rootFactor v (embed d z) := by rw [rootFactor, rootFactor, h.2]
  rw [factor, ite_eq_left h, baseFactor, classSign_eq, normWeight_div hl, hr]
  linear_combination L * normWeight d (δ.val 0 1) * rootFactor v (embed d z) * normWeight_sq (d := d) h.1

theorem factor_inv (hl : LocalClasses d) (z : Torus d) (δ : SL(2, F)) :
    factor v L z⁻¹ δ = factor v L z δ := by
  by_cases h : Matches z δ
  · rw [factor_eq_entry v L hl ((matches_inv_iff z δ).mpr h), factor_eq_entry v L hl h]
  · simp [factor, matches_inv_iff, h]

theorem factor_embed {z : Torus d} (hz : z.val.val.im ≠ 0) :
    factor v L z (embed d z) = baseFactor v L z := by
  rw [factor, ite_eq_left (show Matches z (embed d z) from ⟨hz, rfl⟩), classSign_eq]
  change baseFactor v L z * normWeight d (z.val.val.im / z.val.val.im) = _
  rw [div_self hz, normWeight_one, mul_one]

theorem factor_scaled (hl : LocalClasses d) {z : Torus d} (hz : z.val.val.im ≠ 0) (u : Fˣ) :
    factor v L z (scaled z u) = baseFactor v L z * normSign (Extension d) u := by
  obtain ⟨h, hs⟩ := (hl.2 z hz).2.2.1 u
  rw [factor, ite_eq_left (show Matches z (scaled z u) from ⟨hz, h⟩), hs]

theorem factor_ne_zero_iff [CharZero F] (hl : LocalClasses d) (hL : L ≠ 0)
    (z : Torus d) (δ : SL(2, F)) : factor v L z δ ≠ 0 ↔ Matches z δ := by
  by_cases h : Matches z δ
  · have hd : d ≠ 0 := fun e => (Fact.out : ¬ IsSquare d) (e.symm ▸ IsSquare.zero)
    have hn : normWeight d (δ.val 0 1) ≠ 0 := by
      have he := normWeight_sq (d := d) (((hl.2 z h.1).1 ⟨δ, h.2⟩).1)
      intro e
      simp [e] at he
    have hp : 0 < v (δ.val.trace ^ 2 - 4) := by
      rw [h.trace_sq_sub_four]
      exact v.pos (mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero _ h.1))
    rw [factor_eq_entry v L hl h]
    exact iff_of_true (mul_ne_zero (mul_ne_zero hL hn)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')) h
  · simp [factor, h]

theorem real_factor (hl : LocalStatement) {d : ℝ} [Fact (¬ IsSquare d)]
    {z : Torus d} {δ : SL(2, ℝ)} (h : Matches z δ) :
    factor (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) L z δ =
      L * (if 0 < δ.val 0 1 then 1 else -1) * (Real.sqrt |δ.val.trace ^ 2 - 4| : ℂ) := by
  obtain ⟨hc, hs⟩ := hl.2.1 d
  have hn := ((hc.2 z h.1).1 ⟨δ, h.2⟩).1
  rw [factor_eq_entry _ L hc h, normWeight, dite_eq_left hn, hs]
  rfl

end Langlands.Endoscopy.EllipticSL2
