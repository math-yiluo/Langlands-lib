import Langlands.Analysis.FiniteExponentialPolynomialSamples
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Bounds

/-! # Exact recovery of coefficients from shifted samples -/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace Langlands.Analysis

private theorem norm_shiftedPower_coeff_le (t : ℝ) (j k d : ℕ) (hj : j ≤ d) :
    ‖(((X + C (-(t : ℂ))) ^ j).coeff k)‖ ≤ (2 : ℝ) ^ d * (1 + |t|) ^ d := by
  rw [coeff_X_add_C_pow]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hchoose : (j.choose k : ℝ) ≤ (2 : ℝ) ^ d := by
    exact (by exact_mod_cast Nat.choose_le_two_pow j k : (j.choose k : ℝ) ≤ (2 : ℝ) ^ j).trans
      (pow_le_pow_right₀ (by norm_num) hj)
  have hpow : |t| ^ (j - k) ≤ (1 + |t|) ^ d :=
    (pow_le_pow_left₀ (abs_nonneg t) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) ((Nat.sub_le _ _).trans hj))
  rw [mul_comm ((2 : ℝ) ^ d)]
  exact mul_le_mul hpow hchoose (by positivity) (by positivity)

/-- Every polynomial coefficient of a finite exponential-polynomial sum
with imaginary exponents can be recovered exactly by samples at fixed
shifts of a real base point. The weights grow at most polynomially in
the base point. -/
def ShiftedExponentialPolynomialRecoveryStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] (z : ι → ℂ) (d : ℕ),
    Function.Injective z → (∀ i, (z i).re = 0) →
    ∀ (i : ι) (k : ℕ), ∃ (S : Finset ℝ) (w : ℝ → S → ℂ) (A : ℝ), 0 ≤ A ∧
      (∀ t, ∑ u, ‖w t u‖ ≤ A * (1 + |t|) ^ d) ∧
      ∀ p : ι → ℂ[X], (∀ i, (p i).natDegree ≤ d) → ∀ t,
        (∑ u : S, w t u * (∑ a, (p a).eval ((t + u.val : ℝ) : ℂ) *
          Complex.exp (z a * ((t + u.val : ℝ) : ℂ)))) = (p i).coeff k

set_option maxHeartbeats 650000 in
theorem shiftedExponentialPolynomialRecovery : ShiftedExponentialPolynomialRecoveryStatement := by
  classical
  intro ι _ z d hz hz₀ i k
  obtain ⟨S, read, hread⟩ := finiteExponentialPolynomialSamples z d hz
  let e (t : ℝ) := Complex.exp (-z i * (t : ℂ))
  have he (t : ℝ) : ‖e t‖ = 1 := by
    simp [e, Complex.norm_exp, Complex.mul_re, hz₀]
  let a (t : ℝ) (j : Fin (d + 1)) : ℂ := (((X + C (-(t : ℂ))) ^ j.val).coeff k)
  let b (u : S) (j : Fin (d + 1)) : ℂ := read (fun v => if u = v then 1 else 0) i j
  let w (t : ℝ) (u : S) := e t * ∑ j, a t j * b u j
  let M := (2 : ℝ) ^ d * ∑ u : S, ∑ j : Fin (d + 1), ‖b u j‖
  have hw (t : ℝ) : ∑ u, ‖w t u‖ ≤ M * (1 + |t|) ^ d := by
    simp only [w, norm_mul, he, one_mul]
    calc
      _ ≤ ∑ u : S, ∑ j : Fin (d + 1), ‖a t j‖ * ‖b u j‖ :=
        Finset.sum_le_sum fun u _ => by simpa only [norm_mul] using norm_sum_le _ (fun j => a t j * b u j)
      _ ≤ ∑ u : S, ∑ j : Fin (d + 1), (2 ^ d * (1 + |t|) ^ d) * ‖b u j‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (norm_shiftedPower_coeff_le t j.val k d (Nat.le_of_lt_succ j.isLt))
            (norm_nonneg _)
      _ = _ := by simp only [M, ← Finset.mul_sum]; ring
  refine ⟨S, w, M, by positivity, hw, fun p hp t => ?_⟩
  let P (a : ι) := C (Complex.exp (z a * (t : ℂ))) * (p a).comp (X + C (t : ℂ))
  have hP (a : ι) : (P a).natDegree ≤ d := by
    calc
      _ ≤ (C (Complex.exp (z a * (t : ℂ)))).natDegree + ((p a).comp (X + C (t : ℂ))).natDegree :=
        natDegree_mul_le
      _ ≤ 0 + (p a).natDegree * ((X : ℂ[X]) + C (t : ℂ)).natDegree := by
        rw [natDegree_C]
        exact Nat.add_le_add_left
          (natDegree_comp_le (p := p a) (q := X + C (t : ℂ))) 0
      _ = (p a).natDegree := by simp
      _ ≤ d := hp a
  let g (u : S) := ∑ a, (p a).eval ((t + u.val : ℝ) : ℂ) *
    Complex.exp (z a * ((t + u.val : ℝ) : ℂ))
  have hg (u : S) :
      g u = ∑ a, (P a).eval (u.val : ℂ) * Complex.exp (z a * (u.val : ℂ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [P, eval_mul, eval_C, eval_comp, eval_add, eval_X, Complex.ofReal_add]
    rw [add_comm (t : ℂ) (u.val : ℂ), mul_add, add_comm _ (z a * (t : ℂ)), Complex.exp_add]
    ring
  have hsum (j : Fin (d + 1)) : ∑ u, b u j * g u = read g i j := by
    let L : (S → ℂ) →ₗ[ℂ] ℂ :=
      (LinearMap.proj j : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ).comp ((LinearMap.proj i).comp read)
    have h := LinearMap.pi_apply_eq_sum_univ L g
    symm
    simpa only [L, b, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm] using h
  have hweights : ∑ u, w t u * g u = e t * ∑ j, a t j * (P i).coeff j.val := by
    simp only [w, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.mul_sum, hsum]
    have hg' : g = fun u : S => ∑ a, (P a).eval (u.val : ℂ) * Complex.exp (z a * (u.val : ℂ)) :=
      funext hg
    rw [hg', hread _ hP]
  have hcomp (q : ℂ[X]) (hq : q.natDegree ≤ d) :
      (q.comp (X + C (-(t : ℂ)))).coeff k = ∑ j : Fin (d + 1), a t j * q.coeff j.val := by
    rw [show q.comp (X + C (-(t : ℂ))) = q.eval₂ C (X + C (-(t : ℂ))) from rfl,
      eval₂_eq_sum_range' C (Nat.lt_succ_of_le hq)]
    simp only [finsetSum_coeff, coeff_C_mul]
    calc
      _ = ∑ j : Fin (d + 1), q.coeff j.val * a t j :=
        (Fin.sum_univ_eq_sum_range (fun j => q.coeff j * (((X + C (-(t : ℂ))) ^ j).coeff k)) (d + 1)).symm
      _ = _ := Finset.sum_congr rfl fun j _ => mul_comm _ _
  change ∑ u, w t u * g u = _
  rw [hweights, ← hcomp (P i) (hP i)]
  simp only [P, mul_comp, C_comp, comp_assoc, add_comp, X_comp, add_assoc,
    ← map_add, neg_add_cancel, map_zero, add_zero, comp_X, coeff_C_mul]
  dsimp only [e]
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Repeated frequencies can be grouped before shifted sampling. The samples
recover the sum of the coefficients at a specified imaginary frequency. -/
theorem shiftedExponentialPolynomialRecovery_fiber {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (d : ℕ) (hz : ∀ i, (z i).re = 0)
    (ζ : ℂ) (hζ : ζ.re = 0) (k : ℕ) :
    ∃ (S : Finset ℝ) (w : ℝ → S → ℂ) (A : ℝ), 0 ≤ A ∧
      (∀ t, ∑ u, ‖w t u‖ ≤ A * (1 + |t|) ^ d) ∧
      ∀ p : ι → ℂ[X], (∀ i, (p i).natDegree ≤ d) → ∀ t,
        (∑ u : S, w t u * (∑ a, (p a).eval ((t + u.val : ℝ) : ℂ) *
          Complex.exp (z a * ((t + u.val : ℝ) : ℂ)))) =
          ∑ i, if z i = ζ then (p i).coeff k else 0 := by
  classical
  let M := insert ζ (Set.range z)
  let _ := ((Set.finite_range z).insert ζ).fintype
  let j (i : ι) : M := ⟨z i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩
  let a : M := ⟨ζ, Set.mem_insert _ _⟩
  have hM (b : M) : b.val.re = 0 := by
    rcases Set.mem_insert_iff.mp b.property with h | ⟨i, h⟩
    · exact h ▸ hζ
    · exact h ▸ hz i
  obtain ⟨S, w, A, hA, hw, hrec⟩ :=
    shiftedExponentialPolynomialRecovery (fun b : M => b.val) d Subtype.val_injective hM a k
  refine ⟨S, w, A, hA, hw, ?_⟩
  intro p hp t
  let q (b : M) : ℂ[X] := ∑ i, if j i = b then p i else 0
  have hq (b : M) : (q b).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => by split <;> simp [hp i]
  have hsum (r : ℂ) :
      (∑ b : M, (q b).eval r * Complex.exp (b.val * r)) =
        ∑ i, (p i).eval r * Complex.exp (z i * r) := by
    simp only [q, eval_finsetSum, apply_ite, eval_zero, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [j]
  have hcoeff : (q a).coeff k = ∑ i, if z i = ζ then (p i).coeff k else 0 := by
    simp only [q, finsetSum_coeff, Subtype.ext_iff, j, a]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  rw [← hcoeff]
  simpa only [hsum] using hrec q hq t

end Langlands.Analysis
