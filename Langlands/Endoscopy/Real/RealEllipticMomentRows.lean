import Langlands.Endoscopy.Real.RealEllipticResidues

/-! # A frequency matrix with alternating real structure and prescribed row moments -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticCorner

open EvenOrthogonal EllipticSpin EllipticAxes EllipticWord EllipticFiltration EllipticToral

variable {m : ℕ} {k : Fin m → ℝ}

/-- The two axes of grade zero have opposite coefficients in the extra direction. -/
def middle : Index m → ℂ
  | .inl none => 1
  | .inr none => -1
  | _ => 0

/-- A complement to the cyclic row in the double zero eigenspace. -/
def extra : Index m → ℂ
  | .inl none => if Even m then 1/2 else Complex.I/2
  | .inr none => if Even m then -1/2 else Complex.I/2
  | _ => 0

def exponent (i : Index m) : ℕ := ((m : ℤ) + grade i).toNat

def rowScale (r : ℤ) : ℂ := if r < 0 then (-1 : ℂ)^(-r).toNat else 1/2

def cyclic (k : Fin m → ℝ) (i j : Index m) : ℂ :=
  rowScale (grade i) * seed k j * frequency k j ^ exponent i

/-- The cyclic rows, separated at grade zero by a vector on the zero plane. -/
def momentMatrix (k : Fin m → ℝ) : Mat m := Matrix.of fun i j =>
  cyclic k i j + middle i * extra j

theorem grade_range (i : Index m) : -(m : ℤ) ≤ grade i ∧ grade i ≤ m := by
  rcases i with (_ | i) | (_ | i) <;> simp only [EllipticFiltration.grade,level] <;> omega

theorem exponent_cast (i : Index m) : (exponent i : ℤ) = m + grade i :=
  Int.toNat_of_nonneg (by have := grade_range i; omega)

private theorem grade_real (i : Index m) : grade (realIndex m i) = grade i := by
  unfold realIndex
  split
  · rcases i with (_ | i) | (_ | i) <;> simp [Equiv.swap_apply_def,EllipticFiltration.grade,level]
  simp

private theorem star_scale (r : ℤ) : star (rowScale r) = rowScale r := by
  unfold rowScale
  split <;> simp

private theorem cyclic_right (k : Fin m → ℝ) (i : Index m) (j : Half m) :
    cyclic k i (.inr j) = (-1 : ℂ)^position j * star (cyclic k (realIndex m i) (.inl j)) := by
  unfold cyclic exponent
  rw [grade_real,star_mul,star_mul,star_scale,star_pow]
  simp [seed,frequency]
  ring

private theorem parity (m : ℕ) : (-1 : ℂ)^m = if Even m then 1 else -1 := by
  rcases Nat.even_or_odd m with he|ho
  · simp [he, he.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]

private theorem extra_right (i : Index m) (j : Half m) :
    middle i * extra (.inr j) = (-1 : ℂ)^position j * star (middle (realIndex m i) * extra (.inl j)) := by
  cases j with
  | some j => simp [extra]
  | none =>
    rw [show position (none : Half m) = m from rfl,parity]
    by_cases h : Even m <;> rcases i with (_ | i) | (_ | i) <;>
      simp [realIndex, h, Equiv.swap_apply_def, middle, extra] <;> ring

theorem momentMatrix_columns (k : Fin m → ℝ) : Columns (alternating m) (momentMatrix k) := by
  intro i j
  simp only [momentMatrix, Matrix.of_apply, cyclic_right k i j, extra_right i j, star_add,
    alternating, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one, mul_add]

private theorem cyclic_sum (k : Fin m → ℝ) (i j : Index m) (n : ℕ) :
    ∑ a, cyclic k i a * frequency k a ^ n * cyclic k j a.swap =
      rowScale (grade i) * rowScale (grade j) * (-1 : ℂ) ^ exponent j *
        ∑ a, seed k a * seed k a.swap * frequency k a ^ (exponent i + n + exponent j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cyclic,cyclic,frequency_swap,neg_eq_neg_one_mul (frequency k a),mul_pow,pow_add,pow_add]
  ring

private theorem middle_terms (k : Fin m → ℝ) (i j : Index m) (n : ℕ) (b : Half m) :
    momentMatrix k i (.inl b) * frequency k (.inl b) ^ n * momentMatrix k j (.inr b) +
    momentMatrix k i (.inr b) * frequency k (.inr b) ^ n * momentMatrix k j (.inl b) =
    cyclic k i (.inl b) * frequency k (.inl b) ^ n * cyclic k j (.inr b) +
    cyclic k i (.inr b) * frequency k (.inr b) ^ n * cyclic k j (.inl b) +
      if b = none then (0 : ℂ)^n * (-(middle i * middle j)/2) else 0 := by
  cases b with
  | some b => simp [momentMatrix,extra]
  | none =>
    have h (a : Index m) : cyclic k a (.inr none) = (-1 : ℂ)^m * cyclic k a (.inl none) := by
      simp [cyclic, seed, position, frequency, extend]; ring
    simp only [momentMatrix, Matrix.of_apply, h, parity, frequency, extend, Complex.ofReal_zero,
      zero_mul, neg_zero, ↓reduceIte, extra]
    split
    · ring
    · linear_combination (0 : ℂ)^n * middle i * middle j / 2 * Complex.I_sq

theorem momentMatrix_pair (ha : StrictAnti k) (hp : ∀ t, 0 < k t) (i j : Index m) (n : ℕ)
    (h : grade i + grade j + (n : ℤ) ≤ 0) :
    ∑ a, momentMatrix k i a * frequency k a ^ n * momentMatrix k j a.swap =
    rowScale (grade i) * rowScale (grade j) * (-1 : ℂ) ^ exponent j *
      (if grade i + grade j + (n : ℤ) = 0 then 2 * (-1 : ℂ)^m else 0) +
      (0 : ℂ)^n * (-(middle i * middle j)/2) := by
  have hi := exponent_cast i
  have hj := exponent_cast j
  have he : grade i + grade j + (n : ℤ) = 0 ↔ exponent i + n + exponent j = 2*m := by omega
  simp only [he]
  rw [← seed_moment ha hp (show exponent i + n + exponent j ≤ 2*m by omega),
    ← cyclic_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  simp only [Sum.swap_inl, Sum.swap_inr, middle_terms, Finset.sum_add_distrib]
  simp

end Langlands.Endoscopy.Real.EllipticCorner
