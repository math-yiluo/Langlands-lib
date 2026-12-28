import Langlands.Endoscopy.Real.RealEllipticMomentRows
import Langlands.Endoscopy.Real.RealEllipticTripleProof
import Langlands.Endoscopy.Real.RealEllipticAdjoint

/-! # Leading terms of the Gram matrix and the scaled frequency matrix -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticCorner

open EvenOrthogonal hiding matrix
open EllipticSpin EllipticAxes EllipticWord EllipticFiltration EllipticKilling EllipticClifford
open private EllipticTriple.lowering_entry EllipticTriple.lowering_zero from Langlands.Endoscopy.Real.RealEllipticTripleProof

variable {m : ℕ} {k : Fin m → ℝ}

/-- The Gram endomorphism with respect to the pairing of opposite axes. -/
def gram (Q : Mat m) : Mat m := Q * pairedTranspose Q

/-- Pair the rows after applying the Killing-normalized frequencies to the first row. -/
def frequencyForm (k : Fin m → ℝ) (Q : Mat m) : Mat m :=
  Q * Matrix.diagonal (frequency (scaled k)) * pairedTranspose Q

private theorem middle_zero {i : Index m} (h : grade i ≠ 0) : middle i = 0 := by
  rcases i with (_ | i) | (_ | i) <;> simp [middle,EllipticFiltration.grade,level] at *

private theorem same_axis {i j : Index m} (he : grade i = grade j) (h : grade j ≠ 0) : i = j := by
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [EllipticFiltration.grade,level] at * <;> omega

private theorem middle_pairing {i j : Index m} (hi : grade i = 0) (hj : grade j = 0) :
    (1 : ℂ)/2 + -(middle i * middle j.swap)/2 = if i = j then 1 else 0 := by
  rcases i with (_ | i) | (_ | i) <;> rcases j with (_ | j) | (_ | j) <;>
    simp [EllipticFiltration.grade,level,middle] at * <;> first | omega | norm_num

private theorem sign_product (j : Index m) :
    (-1 : ℂ) ^ exponent j.swap * (-1 : ℂ)^m = (-1 : ℂ) ^ (grade j).natAbs := by
  have h := exponent_cast j.swap
  rw [grade_swap] at h
  by_cases hj : grade j < 0
  · rw [show exponent j.swap = (grade j).natAbs + m by omega, pow_add,mul_assoc,← pow_add,
      ← two_mul, Even.neg_one_pow (even_two_mul m)]
    simp
  · rw [congrArg (fun t : ℕ => (-1 : ℂ)^t) (show m = exponent j.swap + (grade j).natAbs by omega),
      pow_add, ← mul_assoc, ← pow_add,
      ← two_mul, Even.neg_one_pow (even_two_mul (exponent j.swap)), one_mul]

private theorem gram_scale (r : ℤ) :
    rowScale r * rowScale (-r) * (-1 : ℂ) ^ r.natAbs * 2 = if r = 0 then 1/2 else 1 := by
  rcases lt_trichotomy r 0 with h|h|h
  · rw [show r.natAbs = (-r).toNat by omega]
    simp [rowScale, h, not_lt.mpr h.le, ne_of_lt h]
    have he := Even.neg_one_pow (α := ℂ) (even_two_mul (-r).toNat)
    rw [two_mul, pow_add] at he
    linear_combination he
  · subst r; norm_num [rowScale]
  · rw [show r.natAbs = r.toNat by omega]
    simp [rowScale, h, not_lt.mpr h.le, ne_of_gt h]
    have he := Even.neg_one_pow (α := ℂ) (even_two_mul r.toNat)
    rw [two_mul, pow_add] at he
    linear_combination he

private theorem frequency_scale (r : ℤ) :
    rowScale (r-1) * rowScale (-r) * (-1 : ℂ) ^ r.natAbs * 2 = if 0 < r then 1 else -1 := by
  by_cases h : 0 < r
  · rw [show rowScale (r-1) = rowScale r by simp [rowScale, show ¬ r - 1 < 0 by omega, not_lt.mpr h.le],
      gram_scale]
    simp [h,ne_of_gt h]
  · rw [show r.natAbs = (-r).toNat by omega]
    simp only [rowScale, show r - 1 < 0 by omega, show ¬ -r < 0 by omega, h, ↓reduceIte,
      show (-(r-1)).toNat = (-r).toNat + 1 by omega, pow_succ]
    have he := Even.neg_one_pow (α := ℂ) (even_two_mul (-r).toNat)
    rw [two_mul, pow_add] at he
    linear_combination -he

theorem gram_raises (ha : StrictAnti k) (hp : ∀ t, 0 < k t) :
    Raises grade (gram (momentMatrix k)) := by
  intro i j hij
  rw [Matrix.sub_apply,sub_eq_zero,gram,Matrix.mul_apply,Matrix.one_apply]
  have he := momentMatrix_pair ha hp i j.swap 0 (by rw [grade_swap]; omega)
  simp only [grade_swap, Nat.cast_zero, add_zero, pow_zero, mul_one, one_mul] at he
  simp only [pairedTranspose,Matrix.of_apply]
  rw [he]
  by_cases h : grade i = grade j
  · rw [h, add_neg_cancel, ite_eq_left rfl, show ∀ a b : ℂ, a * b * (2 * (-1 : ℂ)^m) =
        a * (b * (-1 : ℂ)^m) * 2 by intros; ring, sign_product, gram_scale]
    by_cases hj : grade j = 0
    · rw [ite_eq_left hj, middle_pairing (h.trans hj) hj]
    · rw [ite_eq_right hj, middle_zero (h ▸ hj : grade i ≠ 0), ite_eq_left (same_axis h hj)]
      ring
  · have hz : middle i * middle j.swap = 0 := by
      by_cases hi : grade i = 0
      · rw [middle_zero (show grade j.swap ≠ 0 by rw [grade_swap]; omega),mul_zero]
      rw [middle_zero hi,zero_mul]
    simp [show grade i + -grade j ≠ 0 by omega, hz, show i ≠ j from fun e => h (congrArg grade e)]

private theorem scaled_frequency (k : Fin m → ℝ) (i : Index m) :
    frequency (scaled k) i = (4 * (m : ℂ))⁻¹ * frequency k i := by
  cases i <;> simp only [frequency,scaled_eq] <;> ring

theorem frequencyForm_leading (ha : StrictAnti k) (hp : ∀ t, 0 < k t)
    (i j : Index m) (hij : grade i < grade j) :
    frequencyForm k (momentMatrix k) i j = matrix (nilpotent m) i j := by
  have he := momentMatrix_pair ha hp i j.swap 1 (by rw [grade_swap]; omega)
  simp only [grade_swap,Nat.cast_one,pow_one,zero_mul,add_zero] at he
  rw [frequencyForm, Matrix.mul_apply, EllipticTriple.lowering_entry]
  simp only [Matrix.mul_diagonal, scaled_frequency, pairedTranspose, Matrix.of_apply]
  conv_lhs =>
    arg 2; ext a
    rw [mul_left_comm, mul_assoc]
  rw [← Finset.mul_sum, he]
  by_cases h : grade j - grade i = 1
  · rw [ite_eq_left h,ite_eq_left (show grade i + -grade j + 1 = 0 by omega),
      show grade i = grade j - 1 by omega, show ∀ a b : ℂ, a * b * (2 * (-1 : ℂ)^m) =
        a * (b * (-1 : ℂ)^m) * 2 by intros; ring, sign_product,frequency_scale]
    split <;> ring
  · simp [h,show grade i + -grade j + 1 ≠ 0 by omega]

theorem nilpotent_zero_below (i j : Index m) (h : grade j - grade i ≠ 1) :
    matrix (nilpotent m) i j = 0 := EllipticTriple.lowering_zero h

end Langlands.Endoscopy.Real.EllipticCorner
