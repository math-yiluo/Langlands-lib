import Langlands.Endoscopy.Real.RealEllipticCornerStatement
import Mathlib.LinearAlgebra.Lagrange

/-! # Signed interpolation weights for the elliptic frequencies -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.EllipticCorner

open EvenOrthogonal EllipticSpin EllipticAxes

variable {m : ℕ} {k : Fin m → ℝ}

/-- Denominator at a squared frequency, including the node zero. -/
def denominator (k : Fin m → ℝ) (i : Half m) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (node k i - node k j)

/-- The positive square root of the absolute interpolation weight for ordered nodes. -/
def amplitude (k : Fin m → ℝ) (i : Half m) : ℝ :=
  Real.sqrt (((-1 : ℝ) ^ position i * denominator k i)⁻¹)

/-- Coefficients of the cyclic row on both axes of each plane. -/
def seed (k : Fin m → ℝ) : Index m → ℂ
  | .inl i => (amplitude k i : ℂ)
  | .inr i => (-1 : ℂ) ^ position i * (amplitude k i : ℂ)

theorem node_injective (ha : StrictAnti k) (hp : ∀ i, 0 < k i) : Function.Injective (node k) := by
  intro i j h
  rcases lt_trichotomy (position i) (position j) with hl | he | hl
  · exact (ne_of_gt (order ha hp hl) h).elim
  · exact position_injective he
  · exact (ne_of_lt (order ha hp hl) h).elim

theorem seed_mul (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (i : Half m) :
    seed k (.inl i) * seed k (.inr i) = ((denominator k i : ℂ))⁻¹ := by
  have hi : 0 < (-1 : ℝ) ^ position i * denominator k i := product_sign ha hp i
  have hr : amplitude k i * ((-1 : ℝ) ^ position i * amplitude k i) = (denominator k i)⁻¹ := by
    rw [mul_left_comm, ← sq, amplitude, Real.sq_sqrt (inv_nonneg.mpr hi.le), mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (by simp), one_mul]
  simpa [seed] using congrArg Complex.ofReal hr

open Polynomial in
theorem interpolation_moment (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {n : ℕ} (hn : n ≤ m) :
    ∑ i, (node k i : ℂ) ^ n / (denominator k i : ℂ) = if n = m then 1 else 0 := by
  have hc : (Finset.univ : Finset (Half m)).card = m + 1 := by simp [Half]
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (node_injective ha hp).injOn
    (P := (X : ℝ[X]) ^ n) (by rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hn)
  rw [hc, Nat.add_sub_cancel, coeff_X_pow] at h
  simpa [denominator, eq_comm, apply_ite Complex.ofReal] using congrArg Complex.ofReal h.symm

theorem frequency_swap (k : Fin m → ℝ) (i : Index m) :
    frequency k i.swap = -frequency k i := by cases i <;> simp [frequency]

theorem even_moment (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {n : ℕ} (hn : n ≤ m) :
    ∑ j, seed k j * seed k j.swap * frequency k j ^ (2*n) =
      2 * (-1 : ℂ)^n * (if n = m then 1 else 0) := by
  rw [← interpolation_moment ha hp hn, Finset.mul_sum, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Sum.swap_inl, Sum.swap_inr, (frequency_pow k i n).1, (frequency_pow k i n).2,
    mul_comm (seed k (.inr i)) (seed k (.inl i)), seed_mul ha hp]
  ring

theorem odd_moment (k : Fin m → ℝ) {n : ℕ} (hn : Odd n) :
    ∑ j, seed k j * seed k j.swap * frequency k j ^ n = 0 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Sum.swap_inl, Sum.swap_inr, frequency, hn.neg_pow]
  ring

theorem seed_moment (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {n : ℕ} (hn : n ≤ 2*m) :
    ∑ j, seed k j * seed k j.swap * frequency k j ^ n =
      if n = 2*m then 2 * (-1 : ℂ)^m else 0 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨t,ht⟩ := he
    rw [← two_mul] at ht
    subst n
    rw [even_moment ha hp (show t ≤ m by omega)]
    split_ifs <;> first | omega | simp_all
  · have hne : n ≠ 2*m := by obtain ⟨j,hj⟩ := ho; omega
    rw [odd_moment k ho]; simp [hne]

end Langlands.Endoscopy.Real.EllipticCorner
