import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-! # Termwise differentiation of polynomial-exponential series on a line -/

set_option autoImplicit false

noncomputable section

open Filter Metric Polynomial Set
open scoped BigOperators

namespace Langlands.Analysis

universe u

private theorem exists_interpolation_bound {d : ℕ} (a : Fin (d + 1) → ℂ)
    (ha : Function.Injective a) {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℂ[X]), p.natDegree ≤ d →
      ∀ w ∈ K, ‖p.eval w‖ ≤ B * ∑ j, ‖p.eval (a j)‖ := by
  let l (j : Fin (d + 1)) := Lagrange.basis Finset.univ a j
  let b (w : ℂ) : ℝ := ∑ j, ‖(l j).eval w‖
  have hb : Continuous b := continuous_finsetSum _ fun j _ =>
    (l j).continuous.norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun p hp w hw => ?_⟩
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    simpa using (natDegree_le_iff_degree_le.mp hp).trans_lt
      (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) from by exact_mod_cast d.lt_succ_self)
  have hinterp : p.eval w = ∑ j, p.eval (a j) * (l j).eval w := by
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, l] using
      congrArg (fun q : ℂ[X] => q.eval w) (Lagrange.eq_interpolate ha.injOn hdeg)
  have hl (j : Fin (d + 1)) : ‖(l j).eval w‖ ≤ max B 0 := by
    refine (Finset.single_le_sum (fun k _ => norm_nonneg ((l k).eval w))
      (Finset.mem_univ j)).trans ?_
    exact (le_abs_self (b w)).trans ((Real.norm_eq_abs (b w) ▸ hB w hw).trans (le_max_left _ _))
  rw [hinterp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_comm (max B 0)]
  exact mul_le_mul_of_nonneg_left (hl j) (norm_nonneg _)

private theorem norm_exp_mul_le_of_re_le {z w : ℂ} {a B r : ℝ}
    (hz : |z.im| ≤ B) (hB : 0 ≤ B) (hw : |w.im| ≤ r)
    (hre : z.re * w.re ≤ z.re * a) :
    ‖Complex.exp (z * w)‖ ≤ Real.exp (B * r) * ‖Complex.exp (z * (a : ℂ))‖ := by
  have him : -(z.im * w.im) ≤ B * r := by
    calc
      -(z.im * w.im) ≤ |z.im * w.im| := neg_le_abs _
      _ = |z.im| * |w.im| := abs_mul _ _
      _ ≤ B * r := mul_le_mul hz hw (abs_nonneg _) hB
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Local absolute summability, a common degree bound, and bounded imaginary
frequencies imply termwise differentiation on the open real domain. -/
def PolynomialExponentialLineDerivativeStatement : Prop :=
  ∀ (ι : Type u) (p : ι → ℂ[X]) (z : ι → ℂ) (d : ℕ) (B : ℝ),
    (∀ i, (p i).natDegree ≤ d) → 0 ≤ B → (∀ i, |(z i).im| ≤ B) →
    ∀ s : Set ℝ, IsOpen s →
      (∀ a ∈ s, Summable fun i => ‖(p i).eval (a : ℂ) * Complex.exp (z i * (a : ℂ))‖) →
      ∀ x ∈ s, ∃ w : ℂ,
        HasSum (fun i => ((p i).derivative.eval (x : ℂ) + z i * (p i).eval (x : ℂ)) *
          Complex.exp (z i * (x : ℂ))) w ∧
        HasDerivAt (fun a : ℝ => ∑' i, (p i).eval (a : ℂ) * Complex.exp (z i * (a : ℂ))) w x

theorem polynomialExponentialLineDerivative : PolynomialExponentialLineDerivativeStatement.{u} :=
    by
  classical
  intro ι p z d B hp hB hz s hs hsum x hx
  let F (i : ι) (w : ℂ) : ℂ := (p i).eval w * Complex.exp (z i * w)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let r := ε / 3
  have hr : 0 < r := div_pos hε (by norm_num)
  let step (j : Fin (d + 1)) := r * (1 + (j.val : ℝ) / (d + 1))
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have hstep (j : Fin (d + 1)) : r ≤ step j ∧ step j < 2 * r := by
    have hj : (j.val : ℝ) < (d : ℝ) + 1 := by exact_mod_cast j.isLt
    have hj0 : 0 ≤ (j.val : ℝ) / (d + 1) := div_nonneg (by positivity) hd.le
    have hj1 : (j.val : ℝ) / (d + 1) < 1 := (div_lt_one hd).mpr hj
    constructor
    · dsimp [step]
      nlinarith
    · dsimp [step]
      nlinarith
  let a (c : ℝ) (j : Fin (d + 1)) := x + c * step j
  have ha (c : ℝ) (hc : c ≠ 0) : Function.Injective fun j => (a c j : ℂ) := by
    intro j k he
    have he' : step j = step k :=
      (mul_left_cancel₀ hc) (add_left_cancel (Complex.ofReal_injective he))
    have hc' : (j.val : ℝ) = k.val :=
      (div_left_inj' hd.ne').mp (add_left_cancel (mul_left_cancel₀ hr.ne' he'))
    exact Fin.ext (by exact_mod_cast hc')
  have ha_mem (c : ℝ) (hc : |c| = 1) (j : Fin (d + 1)) : a c j ∈ s := by
    apply hball
    rw [mem_ball, Real.dist_eq, show a c j - x = c * step j by dsimp [a]; ring,
      abs_mul, hc, one_mul, abs_of_nonneg (hr.le.trans (hstep j).1)]
    have hj := (hstep j).2
    dsimp [r] at hj
    linarith
  let K := closedBall (x : ℂ) r
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M₁, hM₁, hInterp₁⟩ := exists_interpolation_bound _ (ha 1 (by norm_num)) hK
  obtain ⟨M₂, hM₂, hInterp₂⟩ := exists_interpolation_bound _ (ha (-1) (by norm_num)) hK
  let u (c M : ℝ) (i : ι) := (M * Real.exp (B * r)) * ∑ j, ‖F i (a c j : ℂ)‖
  have hu (c M : ℝ) (hc : |c| = 1) : Summable (u c M) := by
    exact (summable_sum (s := Finset.univ) fun j _ => hsum _ (ha_mem c hc j)).mul_left _
  have hu_total : Summable (fun i => u 1 M₁ i + u (-1) M₂ i) :=
    (hu 1 M₁ (by simp)).add (hu (-1) M₂ (by simp))
  have hu_nonneg (c : ℝ) {M : ℝ} (hM : 0 ≤ M) (i : ι) : 0 ≤ u c M i :=
    mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hbound (c M : ℝ) (hM : 0 ≤ M) (i : ι) (w : ℂ) (hw : w ∈ K)
      (heval : ‖(p i).eval w‖ ≤ M * ∑ j, ‖(p i).eval (a c j : ℂ)‖)
      (hle : ∀ j, (z i).re * w.re ≤ (z i).re * a c j) :
      ‖F i w‖ ≤ u c M i := by
    have hw' : ‖w - (x : ℂ)‖ ≤ r := mem_closedBall_iff_norm.mp hw
    have him : |w.im| ≤ r := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (w - (x : ℂ))).trans hw'
    calc
      ‖F i w‖ = ‖(p i).eval w‖ * ‖Complex.exp (z i * w)‖ := norm_mul _ _
      _ ≤ (M * ∑ j, ‖(p i).eval (a c j : ℂ)‖) * ‖Complex.exp (z i * w)‖ :=
        mul_le_mul_of_nonneg_right heval (norm_nonneg _)
      _ = M * ∑ j, ‖(p i).eval (a c j : ℂ)‖ * ‖Complex.exp (z i * w)‖ := by
        rw [mul_assoc, Finset.sum_mul]
      _ ≤ M * ∑ j, Real.exp (B * r) * ‖F i (a c j : ℂ)‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hM
        rw [show ‖F i (a c j : ℂ)‖ =
          ‖(p i).eval (a c j : ℂ)‖ * ‖Complex.exp (z i * (a c j : ℂ))‖ from norm_mul _ _,
          mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (norm_exp_mul_le_of_re_le (hz i) hB him (hle j)) (norm_nonneg _)
      _ = u c M i := by
        dsimp only [u]
        rw [← Finset.mul_sum, mul_assoc]
  have hDom (i : ι) (w : ℂ) (hw : w ∈ ball (x : ℂ) r) :
      ‖F i w‖ ≤ u 1 M₁ i + u (-1) M₂ i := by
    have hwK : w ∈ K := ball_subset_closedBall hw
    have hw' : ‖w - (x : ℂ)‖ ≤ r := mem_closedBall_iff_norm.mp hwK
    have hre : |w.re - x| ≤ r := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (w - (x : ℂ))).trans hw'
    by_cases h : 0 ≤ (z i).re
    · refine (hbound 1 M₁ hM₁ i w hwK (hInterp₁ (p i) (hp i) w hwK) fun j =>
        mul_le_mul_of_nonneg_left ?_ h).trans (le_add_of_nonneg_right (hu_nonneg (-1) hM₂ i))
      have hj := (hstep j).1
      have hre' := (abs_le.mp hre).2
      dsimp [a]
      linarith
    · refine (hbound (-1) M₂ hM₂ i w hwK (hInterp₂ (p i) (hp i) w hwK) fun j =>
        mul_le_mul_of_nonpos_left ?_ (le_of_not_ge h)).trans
          (le_add_of_nonneg_left (hu_nonneg 1 hM₁ i))
      have hj := (hstep j).1
      have hre' := (abs_le.mp hre).1
      dsimp [a]
      linarith
  have hF (i : ι) (w : ℂ) : HasDerivAt (F i)
      (((p i).derivative.eval w + z i * (p i).eval w) * Complex.exp (z i * w)) w := by
    have he : HasDerivAt (fun y : ℂ => Complex.exp (z i * y))
        (Complex.exp (z i * w) * z i) w := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id w).const_mul (z i)).cexp
    convert ((p i).hasDerivAt w).mul he using 1
    ring
  have hDiff (i : ι) : DifferentiableOn ℂ (F i) (ball (x : ℂ) r) :=
    fun w _ => (hF i w).differentiableAt.differentiableWithinAt
  have hxball : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hSum := Complex.hasSum_deriv_of_summable_norm hu_total hDiff isOpen_ball hDom hxball
  have hTotal := Complex.differentiableOn_tsum_of_summable_norm hu_total hDiff isOpen_ball hDom
  refine ⟨_, ?_, ((hTotal.differentiableAt (isOpen_ball.mem_nhds hxball)).hasDerivAt).comp_ofReal⟩
  simpa only [fun i => (hF i (x : ℂ)).deriv] using hSum

end Langlands.Analysis
