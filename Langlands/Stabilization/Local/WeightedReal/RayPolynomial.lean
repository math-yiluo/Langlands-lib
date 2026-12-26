import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! # Polynomial asymptotics along exponential rays -/

noncomputable section

open Filter Polynomial Real
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.Separation

/-- The mean value theorem bounds the logarithmic error by the size of
the input. -/
lemma log_error (x : ℝ) :
    abs (log |exp x - exp (-x)| - log |2 * x|) ≤ |x| := by
  have hpos (y : ℝ) (hy : 0 < y) :
      abs (log |exp y - exp (-y)| - log |2 * y|) ≤ |y| := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope exp exp (neg_lt_self hy)
      continuous_exp.continuousOn (fun z _ => hasDerivAt_exp z)
    rw [sub_neg_eq_add, ← two_mul] at he
    rw [← (eq_div_iff (by positivity : 2 * y ≠ 0)).mp he, abs_mul, abs_of_pos (exp_pos c),
      log_mul (exp_pos c).ne' (abs_pos.mpr (by positivity)).ne', log_exp,
      add_sub_cancel_right, abs_of_pos hy]
    exact (abs_lt.mpr hc).le
  rcases lt_trichotomy 0 x with h | rfl | h
  · exact hpos x h
  · simp
  · simpa [abs_sub_comm (exp (-x)), mul_neg] using hpos (-x) (neg_pos.mpr h)

/-- An error tending to zero after multiplication by every polynomial. -/
def RayPolynomial (f : ℝ → ℂ) (P : ℂ[X]) : Prop :=
  ∀ Q : ℂ[X], Tendsto (fun t : ℝ => (f t - P.eval (t : ℂ)) * Q.eval (t : ℂ)) atTop (𝓝 0)

namespace RayPolynomial

variable {f g : ℝ → ℂ} {P Q : ℂ[X]}

lemma tendsto (h : RayPolynomial f P) :
    Tendsto (fun t : ℝ => f t - P.eval (t : ℂ)) atTop (𝓝 0) := by
  simpa using h 1

lemma add (hf : RayPolynomial f P) (hg : RayPolynomial g Q) :
    RayPolynomial (fun t => f t + g t) (P + Q) := by
  intro R
  simpa only [eval_add, add_sub_add_comm, add_mul, add_zero] using (hf R).add (hg R)

lemma const (c : ℂ) : RayPolynomial (fun _ => c) (C c) := by
  intro R
  simp

lemma mul (hf : RayPolynomial f P) (hg : RayPolynomial g Q) :
    RayPolynomial (fun t => f t * g t) (P * Q) := by
  intro R
  have h := (((hf R).mul hg.tendsto).add (hf (Q * R))).add (hg (P * R))
  simp only [zero_mul, add_zero] at h
  apply h.congr
  intro t
  simp only [eval_mul]
  ring

lemma prod {ι : Type*} (s : Finset ι) {u : ι → ℝ → ℂ} {A : ι → ℂ[X]}
    (h : ∀ i ∈ s, RayPolynomial (u i) (A i)) :
    RayPolynomial (fun t => ∏ i ∈ s, u i t) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite limit determines the constant coefficient. -/
lemma eval_zero (hf : RayPolynomial f P) {c : ℂ} (h : Tendsto f atTop (𝓝 c)) :
    P.eval 0 = c := by
  have hl : Tendsto (fun t : ℝ => P.eval (t : ℂ)) atTop (𝓝 c) := by
    simpa using h.sub hf.tendsto
  have hd : P.degree ≤ 0 := by
    by_contra! hd
    have hz : Tendsto (fun t : ℝ => ‖(t : ℂ)‖) atTop atTop := by
      simpa using (tendsto_abs_atTop_atTop : Tendsto (fun x : ℝ => |x|) atTop atTop)
    exact not_tendsto_atTop_of_tendsto_nhds hl.norm (P.tendsto_norm_atTop hd hz)
  have hc : Tendsto (fun _ : ℝ => P.eval 0) atTop (𝓝 c) := by
    rw [eq_C_of_degree_le_zero hd] at hl ⊢
    simpa using hl
  exact tendsto_nhds_unique tendsto_const_nhds hc

private lemma expLimit (P : ℂ[X]) :
    Tendsto (fun t : ℝ => P.eval (t : ℂ) * (exp (-t) : ℂ)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    have hl := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    simpa [Function.comp_def, mul_assoc] using hl.const_mul c
  | add P Q hP hQ => simpa [add_mul] using hP.add hQ

/-- Each hyperbolic sine factor has a linear logarithmic asymptotic. -/
lemma factor (x : ℝ) (hx : x ≠ 0) :
    RayPolynomial (fun t => (log |exp (exp (-t) * x) - exp (-(exp (-t) * x))| : ℂ))
      (C (log |2 * x| : ℂ) - X) := by
  intro Q
  have hlim := (expLimit Q).norm.mul_const |x|
  simp only [norm_zero, zero_mul] at hlim
  refine squeeze_zero_norm ?_ hlim
  intro t
  have he : log |2 * (exp (-t) * x)| = log |2 * x| - t := by
    rw [mul_left_comm, abs_mul, abs_of_pos (exp_pos _), log_mul (exp_pos _).ne'
      (abs_pos.mpr (mul_ne_zero (by norm_num) hx)).ne', log_exp]
    ring
  have herr := log_error (exp (-t) * x)
  rw [he, abs_mul (exp (-t)) x, abs_of_pos (exp_pos _)] at herr
  simp only [eval_sub, eval_C, eval_X, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right herr (norm_nonneg (Q.eval (t : ℂ)))

end RayPolynomial

end Langlands.Stabilization.Local.WeightedReal.Separation
