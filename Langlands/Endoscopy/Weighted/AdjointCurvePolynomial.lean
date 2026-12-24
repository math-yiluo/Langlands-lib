import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Basic

/-! # Scalar evaluation of polynomials with operator coefficients -/

noncomputable section

open Polynomial

namespace Langlands.Endoscopy.Weighted.AdjointCurve

variable {k R S : Type*} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]

/-- Evaluation at a central scalar. -/
def ev (a : k) : R[X] →+* R :=
  eval₂RingHom' (RingHom.id R) (algebraMap k R a) (fun r => (Algebra.commutes a r).symm)

@[simp] theorem ev_monomial (a : k) (i : ℕ) (b : R) :
    ev a (monomial i b) = a ^ i • b := by
  change eval₂ _ _ _ = _
  rw [eval₂_monomial, RingHom.id_apply, ← map_pow, ← Algebra.commutes, Algebra.smul_def]

@[simp] theorem ev_C (a : k) (b : R) : ev a (C b) = b := by
  rw [← monomial_zero_left, ev_monomial, pow_zero, one_smul]

@[simp] theorem ev_X (a : k) : ev a (X : R[X]) = algebraMap k R a := by
  exact eval₂_X _ _

@[simp] theorem ev_zero (A : R[X]) : ev (0 : k) A = A.coeff 0 := by
  induction A using Polynomial.induction_on' with
  | add A B hA hB => rw [map_add, hA, hB, coeff_add]
  | monomial i b => cases i <;> simp

/-- Apply a linear map to each coefficient, with no multiplicativity hypothesis. -/
def transform (f : R →ₗ[k] S) (A : R[X]) : S[X] :=
  ∑ i ∈ A.support, monomial i (f (A.coeff i))

theorem coeff_transform (f : R →ₗ[k] S) (A : R[X]) (i : ℕ) :
    (transform f A).coeff i = f (A.coeff i) := by
  rw [transform, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split <;> simp_all

theorem ev_transform (f : R →ₗ[k] S) (a : k) (A : R[X]) :
    ev a (transform f A) = f (ev a A) := by
  conv => rhs; rw [A.as_sum_support]
  simp [transform, map_sum]

theorem ev_ext [Infinite k] {A B : R[X]} (h : ∀ a : k, ev a A = ev a B) : A = B := by
  apply sub_eq_zero.mp
  ext i
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [← coeff_transform]
  suffices transform f (A - B) = 0 by rw [this, coeff_zero]
  apply Polynomial.funext
  intro a
  have he : ∀ P : k[X], P.eval a = ev a P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => rw [eval_add, hp, hq, map_add]
    | monomial i b => rw [eval_monomial, ev_monomial, smul_eq_mul, mul_comm]
  rw [he, ev_transform, map_sub, h, sub_self, map_zero, eval_zero]

/-- A finite operator series evaluated after the substitution `T ↦ T^(n+1)`. -/
def stretch (D : ℕ → R) (n N : ℕ) : R[X] :=
  ∑ i ∈ Finset.range N, monomial ((n+1)*i) (D i)

theorem ev_stretch (a : k) (D : ℕ → R) (n N : ℕ) :
    ev a (stretch D n N) = ∑ i ∈ Finset.range N, (a ^ (n+1)) ^ i • D i := by
  simp only [stretch, map_sum, ev_monomial, pow_mul]

/-- The differential equation for a stretched system of divided powers. -/
theorem derivative_stretch (D : ℕ → R) (n N : ℕ) (hN : D N = 0)
    (hd : ∀ i, D 1 * D i = (i+1 : ℕ) • D (i+1)) :
    derivative (stretch D n N) = monomial n ((n+1) • D 1) * stretch D n N := by
  have hs : stretch D n N = stretch D n (N+1) := by
    simp [stretch, Finset.sum_range_succ, hN]
  conv => lhs; rw [hs, stretch, Finset.sum_range_succ']
  rw [map_add, Nat.mul_zero, monomial_zero_left, derivative_C, add_zero, map_sum, stretch,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_monomial, monomial_mul_monomial, smul_mul_assoc, hd, smul_smul,
    ← Nat.cast_comm, ← nsmul_eq_mul]
  rw [show (n + 1) * (i + 1) - 1 = n + (n + 1) * i by rw [Nat.mul_succ]; omega]

/-- Each positive index below the characteristic can be divided out. -/
theorem index_ne_zero {n : ℕ} (hn : n+1 < ringChar k) : ((n+1 : ℕ) : k) ≠ 0 := by
  intro h
  exact hn.not_ge (Nat.le_of_dvd (Nat.succ_pos n) (ringChar.dvd h))

private theorem coeff_solution (A : R[X]) (b : R) (h : derivative A = C b * A)
    (i : ℕ) (hi : i < ringChar k) :
    A.coeff i = (i.factorial : k)⁻¹ • (b ^ i * A.coeff 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hc := congrArg (fun P => coeff P i) h
    simp only [coeff_derivative, coeff_C_mul, ← Nat.cast_succ, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul k] at hc
    rw [← inv_smul_smul₀ (index_ne_zero hi) (A.coeff (i+1)), hc, ih (by omega),
      mul_smul_comm, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ', mul_assoc]

/-- Evaluation of a low-degree solution of the constant-coefficient equation. -/
theorem ev_solution (A : R[X]) (b : R) (h : derivative A = C b * A)
    (hd : A.natDegree < ringChar k) (a : k) :
    ev a A = (∑ i ∈ Finset.range (ringChar k), (a ^ i / (i.factorial : k)) • b ^ i) *
      A.coeff 0 := by
  conv => lhs; rw [A.as_sum_range' _ hd]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ev_monomial, coeff_solution A b h i (Finset.mem_range.mp hi), div_eq_mul_inv,
    smul_smul, smul_mul_assoc]

private def shift (a : k) : R[X] →+* R[X] :=
  eval₂RingHom' C (X + C (algebraMap k R a)) fun r =>
    (commute_X (C r)).symm.add_right (Commute.map (show Commute r (algebraMap k R a) from (Algebra.commutes a r).symm) C)

private theorem shift_C (a : k) (b : R) : shift a (C b) = C b := eval₂_C _ _

private theorem shift_X (a : k) : shift a (X : R[X]) = X + C (algebraMap k R a) :=
  eval₂_X _ _

private theorem derivative_shift (a : k) (A : R[X]) :
    derivative (shift a A) = shift a (derivative A) := by
  induction A using Polynomial.induction_on with
  | C b => simp [shift_C]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | monomial i b ih =>
    rw [pow_succ, ← mul_assoc, map_mul, derivative_mul, ih]
    conv => rhs; rw [derivative_mul, map_add, map_mul (shift a), map_mul (shift a) _ (derivative X)]
    rw [shift_X, map_add, derivative_C, derivative_X, map_one, add_zero]

private theorem ev_shift (a t : k) (A : R[X]) : ev t (shift a A) = ev (t+a) A := by
  induction A using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, hp, hq]
  | monomial i b => simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, shift_C,
      shift_X, ev_C, ev_X, map_add]

private theorem degree_shift (a : k) (A : R[X]) : (shift a A).natDegree ≤ A.natDegree := by
  conv => lhs; rw [A.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [map_mul, map_pow, shift_C, shift_X]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  apply natDegree_pow_le.trans
  have hd : (X + C (algebraMap k R a)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
  exact (Nat.mul_le_mul_left i hd).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- Translation preserves the differential equation and the degree bound. -/
theorem ev_add_solution (A : R[X]) (b : R) (h : derivative A = C b * A)
    (hd : A.natDegree < ringChar k) (h0 : A.coeff 0 = 1) (t a : k) :
    ev (t+a) A = ev t A * ev a A := by
  have hs : derivative (shift a A) = C b * shift a A := by
    rw [derivative_shift, h, map_mul, shift_C]
  rw [← ev_shift, ev_solution _ _ hs ((degree_shift a A).trans_lt hd),
    ← ev_zero (k := k), ev_shift, zero_add, ev_solution A b h hd t, h0, mul_one]

end Langlands.Endoscopy.Weighted.AdjointCurve
