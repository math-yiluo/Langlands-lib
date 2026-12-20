import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Truncated exponential and logarithm of nilpotent elements

For a field `F`, an `F`-algebra `A` and `N : ℕ`, `uexp F N a` is the exponential series of `a`
truncated after the terms of degree `< N`, and `ulog F N g` is the logarithm series of `g`
around `1`, truncated in the same way.  When `a ^ N = 0` and `(g - 1) ^ N = 0`, and `F` has
characteristic zero, these are mutually inverse, and `uexp` turns sums of commuting elements
into products.
-/

namespace Langlands.GroupScheme.Unipotent

open Finset Polynomial
open scoped Nat

section Defs

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A]

/-- The exponential series truncated before degree `N`: `∑_{i < N} a ^ i / i!`. -/
noncomputable def uexp (N : ℕ) (a : A) : A :=
  ∑ i ∈ range N, ((i ! : F)⁻¹) • a ^ i

/-- The logarithm series truncated before degree `N`:
`∑_{0 < i < N} (-1) ^ (i + 1) (g - 1) ^ i / i` (the term `i = 0` has coefficient `0`). -/
noncomputable def ulog (N : ℕ) (g : A) : A :=
  ∑ i ∈ range N, ((-1 : F) ^ (i + 1) / i) • (g - 1) ^ i

end Defs

section Ring

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

theorem map_uexp {A' : Type*} [Ring A'] [Algebra F A'] (f : A →ₐ[F] A') (N : ℕ) (a : A) :
    f (uexp F N a) = uexp F N (f a) := by
  simp only [uexp, map_sum, map_smul, map_pow]

theorem map_ulog {A' : Type*} [Ring A'] [Algebra F A'] (f : A →ₐ[F] A') (N : ℕ) (g : A) :
    f (ulog F N g) = ulog F N (f g) := by
  simp only [ulog, map_sum, map_smul, map_pow, map_sub, map_one]

theorem uexp_succ (n : ℕ) (a : A) :
    uexp F (n + 1) a = 1 + a * ∑ i ∈ range n, (((i + 1) ! : F)⁻¹) • a ^ i := by
  rw [uexp, sum_range_succ', mul_sum]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, mul_smul_comm,
    ← pow_succ']
  rw [add_comm]

theorem uexp_zero_right (n : ℕ) : uexp F (n + 1) (0 : A) = 1 := by
  rw [uexp_succ, zero_mul, add_zero]

theorem ulog_succ (n : ℕ) (g : A) :
    ulog F (n + 1) g =
      (g - 1) * ∑ i ∈ range n, ((-1 : F) ^ (i + 1 + 1) / (i + 1 : ℕ)) • (g - 1) ^ i := by
  rw [ulog, sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, div_zero, zero_smul, add_zero, mul_smul_comm, ← pow_succ']

theorem ulog_one (N : ℕ) : ulog F N (1 : A) = 0 := by
  cases N with
  | zero => simp [ulog]
  | succ n => rw [ulog_succ, sub_self, zero_mul]

theorem uexp_sub_one_pow {N : ℕ} {a : A} (ha : a ^ N = 0) : (uexp F N a - 1) ^ N = 0 := by
  cases N with
  | zero => rw [pow_zero] at ha ⊢; exact ha
  | succ n =>
    rw [uexp_succ, add_sub_cancel_left,
      (Commute.sum_right _ _ _ fun i _ => ((Commute.refl a).pow_right i).smul_right _).mul_pow,
      ha, zero_mul]

theorem ulog_pow {N : ℕ} {g : A} (hg : (g - 1) ^ N = 0) : (ulog F N g) ^ N = 0 := by
  cases N with
  | zero => rw [pow_zero] at hg ⊢; exact hg
  | succ n =>
    rw [ulog_succ,
      (Commute.sum_right _ _ _ fun i _ =>
        ((Commute.refl (g - 1)).pow_right i).smul_right _).mul_pow, hg, zero_mul]

/-- Comparison with Mathlib's exponential of nilpotent elements, for a `ℚ`-module structure
on `A` induced from `F`. -/
private theorem uexp_eq_exp_aux [CharZero F] (inst : Module ℚ A)
    (hinst : ∀ (q : ℚ) (x : A), q • x = (algebraMap ℚ F q) • x) {N : ℕ} {a : A}
    (ha : a ^ N = 0) : uexp F N a = IsNilpotent.exp a := by
  rw [IsNilpotent.exp_eq_sum ha, uexp]
  refine sum_congr rfl fun i _ => ?_
  rw [hinst, map_inv₀, map_natCast]

theorem uexp_add_of_commute [CharZero F] {N : ℕ} {a b : A} (hab : Commute a b)
    (ha : a ^ N = 0) (hb : b ^ N = 0) (hab' : (a + b) ^ N = 0) :
    uexp F N (a + b) = uexp F N a * uexp F N b := by
  let inst : Module ℚ A := Module.compHom A (algebraMap ℚ F)
  have hinst : ∀ (q : ℚ) (x : A), q • x = (algebraMap ℚ F q) • x := fun _ _ => rfl
  rw [uexp_eq_exp_aux inst hinst ha, uexp_eq_exp_aux inst hinst hb,
    uexp_eq_exp_aux inst hinst hab']
  exact IsNilpotent.exp_add_of_commute hab ⟨N, ha⟩ ⟨N, hb⟩

theorem uexp_mul_uexp_neg [CharZero F] {N : ℕ} {a : A} (ha : a ^ N = 0) :
    uexp F N a * uexp F N (-a) = 1 := by
  cases N with
  | zero =>
    have : Subsingleton A := subsingleton_of_zero_eq_one (by rw [pow_zero] at ha; exact ha.symm)
    exact Subsingleton.elim _ _
  | succ n =>
    rw [← uexp_add_of_commute (Commute.neg_right (Commute.refl a)) ha
      (by rw [neg_pow, ha, mul_zero]) (by rw [add_neg_cancel, zero_pow n.succ_ne_zero]),
      add_neg_cancel, uexp_zero_right]

theorem uexp_neg_mul_uexp [CharZero F] {N : ℕ} {a : A} (ha : a ^ N = 0) :
    uexp F N (-a) * uexp F N a = 1 := by
  have h := uexp_mul_uexp_neg (F := F) (a := -a) (by rw [neg_pow, ha, mul_zero])
  rwa [neg_neg] at h

end Ring

section Eval

variable {F : Type*} [Field F] {B : Type*} [CommRing B] [Algebra F B]

theorem eval_eq_aeval_restrictScalars (x : B) (p : B[X]) :
    p.eval x = (aeval x).restrictScalars F p := by
  rw [AlgHom.restrictScalars_apply, coe_aeval_eq_eval]

theorem eval_uexp (N : ℕ) (x : B) (p : B[X]) : (uexp F N p).eval x = uexp F N (p.eval x) := by
  rw [eval_eq_aeval_restrictScalars (F := F), map_uexp, ← eval_eq_aeval_restrictScalars]

theorem eval_ulog (N : ℕ) (x : B) (p : B[X]) : (ulog F N p).eval x = ulog F N (p.eval x) := by
  rw [eval_eq_aeval_restrictScalars (F := F), map_ulog, ← eval_eq_aeval_restrictScalars]

end Eval

section Comm

variable {F : Type*} [Field F] [CharZero F] {B : Type*} [CommRing B] [Algebra F B]

theorem isUnit_natCast_add_one (F : Type*) [Field F] [CharZero F] [Algebra F B] (n : ℕ) :
    IsUnit ((n : B) + 1) := by
  have h : IsUnit ((n : F) + 1) := (Nat.cast_add_one_ne_zero n).isUnit
  simpa using h.map (algebraMap F B)

theorem C_natCast_add_one_mul (F : Type*) [Field F] [Algebra F B] (i : ℕ) (p : B[X]) :
    C ((i : B) + 1) * p = ((i : F) + 1) • p := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  simp

/-- Over a commutative algebra over a field of characteristic zero, a polynomial with zero
derivative takes the same value everywhere. -/
theorem eval_eq_of_derivative_eq_zero (F : Type*) [Field F] [CharZero F] [Algebra F B]
    {p : B[X]} (hp : derivative p = 0) (x y : B) : p.eval x = p.eval y := by
  have hC : p = C (p.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have h := congrArg (fun q => coeff q n) hp
      simp only [coeff_derivative, coeff_zero] at h
      rw [coeff_C_succ]
      exact ((isUnit_natCast_add_one F n).mul_left_eq_zero).1 h
  rw [hC, eval_C, eval_C]

/-- The derivative of a truncated exponential of a polynomial `L` with `L ^ N = 0`. -/
theorem derivative_uexp {N : ℕ} {L : B[X]} (hL : L ^ N = 0) :
    derivative (uexp F N L) = derivative L * uexp F N L := by
  cases N with
  | zero => simp [uexp]
  | succ n =>
    have hu : IsUnit (C ((n : B) + 1)) := (isUnit_natCast_add_one F n).map C
    have h1 : L ^ n * derivative L = 0 := by
      have h := congrArg derivative hL
      rw [derivative_pow_succ, derivative_zero, mul_assoc] at h
      exact hu.mul_right_eq_zero.1 h
    have hR : derivative L * uexp F (n + 1) L =
        ∑ i ∈ range n, ((i ! : F)⁻¹) • (L ^ i * derivative L) := by
      rw [uexp, sum_range_succ, mul_add, mul_smul_comm, mul_comm (derivative L) (L ^ n), h1,
        smul_zero, add_zero, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, mul_comm (derivative L)]
    have hL' : derivative (uexp F (n + 1) L) =
        ∑ i ∈ range n, ((i ! : F)⁻¹) • (L ^ i * derivative L) := by
      rw [uexp, derivative_sum, sum_range_succ']
      simp only [pow_zero, derivative_smul, derivative_one, smul_zero, add_zero,
        derivative_pow_succ]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, C_natCast_add_one_mul F, smul_smul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    rw [hL', hR]

/-- The derivative of a truncated logarithm of `1 + M` for a polynomial `M` with `M ^ N = 0`. -/
theorem derivative_ulog_mul {N : ℕ} {M : B[X]} (hM : M ^ N = 0) :
    derivative (ulog F N (1 + M)) * (1 + M) = derivative M := by
  cases N with
  | zero =>
    have : Subsingleton B[X] :=
      subsingleton_of_zero_eq_one (by rw [pow_zero] at hM; exact hM.symm)
    exact Subsingleton.elim _ _
  | succ n =>
    have hu : IsUnit (C ((n : B) + 1)) := (isUnit_natCast_add_one F n).map C
    have h1 : M ^ n * derivative M = 0 := by
      have h := congrArg derivative hM
      rw [derivative_pow_succ, derivative_zero, mul_assoc] at h
      exact hu.mul_right_eq_zero.1 h
    have hD : derivative (ulog F (n + 1) (1 + M)) =
        (∑ i ∈ range n, (-M) ^ i) * derivative M := by
      rw [ulog, derivative_sum, sum_range_succ', sum_mul]
      simp only [add_sub_cancel_left, Nat.cast_zero, div_zero, zero_smul, derivative_zero,
        add_zero, derivative_smul, derivative_pow_succ]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, C_natCast_add_one_mul F, smul_smul, ← neg_one_smul F M, smul_pow,
        smul_mul_assoc]
      congr 1
      rw [Nat.cast_succ]
      field_simp
      ring
    have hg : (∑ i ∈ range n, (-M) ^ i) * (1 + M) = 1 - (-M) ^ n := by
      have := geom_sum_mul (-M) n
      linear_combination -this
    rw [hD, mul_right_comm, hg, sub_mul, one_mul, neg_pow, mul_assoc, h1, mul_zero, sub_zero]


/-- `ulog ∘ uexp = id` on elements with `b ^ N = 0` of a commutative algebra. -/
theorem ulog_uexp_of_comm {N : ℕ} {b : B} (hb : b ^ N = 0) : ulog F N (uexp F N b) = b := by
  cases N with
  | zero =>
    have : Subsingleton B := subsingleton_of_zero_eq_one (by rw [pow_zero] at hb; exact hb.symm)
    exact Subsingleton.elim _ _
  | succ n =>
    have hL : (C b * X) ^ (n + 1) = 0 := by rw [mul_pow, ← C_pow, hb, C_0, zero_mul]
    have he1 : (uexp F (n + 1) (C b * X) - 1) ^ (n + 1) = 0 := uexp_sub_one_pow hL
    have hee : 1 + (uexp F (n + 1) (C b * X) - 1) = uexp F (n + 1) (C b * X) := by abel
    have hunit : IsUnit (uexp F (n + 1) (C b * X)) := by
      have := IsNilpotent.isUnit_one_add ⟨_, he1⟩
      rwa [hee] at this
    have hd : derivative (ulog F (n + 1) (uexp F (n + 1) (C b * X))) *
        uexp F (n + 1) (C b * X) = C b * uexp F (n + 1) (C b * X) := by
      have h := derivative_ulog_mul (F := F) he1
      rw [hee] at h
      rw [h, derivative_sub, derivative_one, sub_zero, derivative_uexp hL, derivative_C_mul_X]
    have hd' : derivative (ulog F (n + 1) (uexp F (n + 1) (C b * X)) - C b * X) = 0 := by
      rw [derivative_sub, derivative_C_mul_X, hunit.mul_left_inj.1 hd, sub_self]
    have key := eval_eq_of_derivative_eq_zero F hd' 1 0
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one, mul_zero, sub_zero, eval_ulog,
      eval_uexp] at key
    rwa [uexp_zero_right, ulog_one, sub_eq_zero] at key

/-- `uexp ∘ ulog = id` on elements `1 + c` with `c ^ N = 0` of a commutative algebra. -/
theorem uexp_ulog_of_comm {N : ℕ} {c : B} (hc : c ^ N = 0) :
    uexp F N (ulog F N (1 + c)) = 1 + c := by
  cases N with
  | zero =>
    have : Subsingleton B := subsingleton_of_zero_eq_one (by rw [pow_zero] at hc; exact hc.symm)
    exact Subsingleton.elim _ _
  | succ n =>
    have hM : (C c * X) ^ (n + 1) = 0 := by rw [mul_pow, ← C_pow, hc, C_0, zero_mul]
    have hl : (ulog F (n + 1) (1 + C c * X)) ^ (n + 1) = 0 :=
      ulog_pow (by rw [add_sub_cancel_left]; exact hM)
    have hPu : IsUnit (1 + C c * X) := IsNilpotent.isUnit_one_add ⟨_, hM⟩
    obtain ⟨q, hq⟩ : ∃ q, (1 + C c * X) * q = 1 := ⟨_, hPu.mul_val_inv⟩
    have hlP : derivative (ulog F (n + 1) (1 + C c * X)) * (1 + C c * X) = C c := by
      rw [derivative_ulog_mul hM, derivative_C_mul_X]
    have hdl : derivative (ulog F (n + 1) (1 + C c * X)) = C c * q := by
      linear_combination (derivative (ulog F (n + 1) (1 + C c * X))) * hq.symm + q * hlP
    have hdq : derivative q = -(q * C c * q) := by
      have h : C c * q + (1 + C c * X) * derivative q = 0 := by
        have := congrArg derivative hq
        rwa [derivative_mul, derivative_add, derivative_one, zero_add, derivative_C_mul_X] at this
      linear_combination (-derivative q) * hq + q * h
    have hd0 : derivative (uexp F (n + 1) (ulog F (n + 1) (1 + C c * X)) * q) = 0 := by
      rw [derivative_mul, derivative_uexp hl, hdl, hdq]
      ring
    have key := eval_eq_of_derivative_eq_zero F hd0 1 0
    have hq1 := congrArg (eval 1) hq
    have hq0 := congrArg (eval 0) hq
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X, mul_one, mul_zero, add_zero,
      one_mul, eval_uexp, eval_ulog] at key hq1 hq0
    simp only [ulog_one, uexp_zero_right, one_mul, hq0] at key
    linear_combination (1 + c) * key - (uexp F (n + 1) (ulog F (n + 1) (1 + c))) * hq1

end Comm

section Transfer

variable {F : Type*} [Field F] [CharZero F] {A : Type*} [Ring A] [Algebra F A]

/-- The `F`-algebra map `F[X] ⧸ (X ^ N) → A` sending the class of `X` to `a`, if `a ^ N = 0`. -/
private noncomputable def truncLift (F : Type*) [Field F] [Algebra F A] (N : ℕ) (a : A)
    (ha : a ^ N = 0) : (F[X] ⧸ Ideal.span {(X : F[X]) ^ N}) →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ (aeval a) fun x hx => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, map_pow, aeval_X, ha, mul_zero]

omit [CharZero F] in
private theorem truncLift_mk (N : ℕ) (a : A) (ha : a ^ N = 0) :
    truncLift F N a ha (Ideal.Quotient.mk _ X) = a := by
  rw [truncLift, Ideal.Quotient.liftₐ_apply]
  exact aeval_X a

private theorem mk_X_pow (F : Type*) [Field F] (N : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ N}) X) ^ N = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- `ulog ∘ uexp = id` on elements with `a ^ N = 0`. -/
theorem ulog_uexp {N : ℕ} {a : A} (ha : a ^ N = 0) : ulog F N (uexp F N a) = a := by
  rw [← truncLift_mk (F := F) N a ha, ← map_uexp, ← map_ulog,
    ulog_uexp_of_comm (mk_X_pow F N)]

/-- `uexp ∘ ulog = id` on elements `g` with `(g - 1) ^ N = 0`. -/
theorem uexp_ulog {N : ℕ} {g : A} (hg : (g - 1) ^ N = 0) : uexp F N (ulog F N g) = g := by
  have h := congrArg (truncLift F N (g - 1) hg) (uexp_ulog_of_comm (F := F) (mk_X_pow F N))
  rw [map_uexp, map_ulog, map_add, map_one, truncLift_mk, add_sub_cancel] at h
  exact h

end Transfer

end Langlands.GroupScheme.Unipotent
