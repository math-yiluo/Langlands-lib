import Langlands.Analysis.OpenSetPolynomialInterpolation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Continuous differentiability of multivariable polynomial-exponential sums -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff

namespace Langlands.Analysis

universe u v

private def realPolynomialValue {σ : Type u} (p : MvPolynomial σ ℂ) (x : σ → ℝ) : ℂ :=
  p.eval (fun k => (x k : ℂ))

private theorem contDiff_realPolynomialValue {σ : Type u} [Fintype σ]
    (p : MvPolynomial σ ℂ) : ContDiff ℝ ∞ (realPolynomialValue p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change ContDiff ℝ ∞ (fun x : σ → ℝ => (MvPolynomial.C c).eval (fun k => (x k : ℂ)))
    simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : σ → ℝ => c))
  | add p q hp hq =>
    change ContDiff ℝ ∞ (fun x => realPolynomialValue (p + q) x)
    simpa only [realPolynomialValue, MvPolynomial.eval_add] using hp.add hq
  | mul_X p k hp =>
    have hcoord : ContDiff ℝ ∞ (fun x : σ → ℝ => (x k : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : σ => ℝ) k)
    change ContDiff ℝ ∞ (fun x => realPolynomialValue (p * MvPolynomial.X k) x)
    simpa only [realPolynomialValue, MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hcoord

private def coordinateFrequency {σ : Type u} [Fintype σ] (z : σ → ℂ) :
    (σ → ℝ) →L[ℝ] ℂ :=
  ∑ k, z k • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))

private theorem coordinateFrequency_apply {σ : Type u} [Fintype σ] (z : σ → ℂ)
    (x : σ → ℝ) : coordinateFrequency z x = ∑ k, z k * (x k : ℂ) := by
  simp [coordinateFrequency, smul_eq_mul]

private theorem norm_coordinateFrequency_le {σ : Type u} [Fintype σ] (z : σ → ℂ) {B : ℝ}
    (hB : ∀ k, |(z k).im| ≤ B) :
    ‖coordinateFrequency z‖ ≤ (∑ k, |(z k).re|) + Fintype.card σ * B := by
  have hsum : ∑ k : σ, (|(z k).re| + B) = (∑ k, |(z k).re|) + Fintype.card σ * B := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  apply ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · exact Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hB k))
  intro x
  rw [coordinateFrequency_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add_right (hB k) _))
    (norm_le_pi_norm x k) (norm_nonneg _) ((abs_nonneg _).trans (le_add_of_nonneg_right
      ((abs_nonneg _).trans (hB k))))

private theorem exp_frequency_bound {σ : Type u} [Fintype σ] {z : σ → ℂ} {B r : ℝ}
    (hB : 0 ≤ B) (hz : ∀ k, |(z k).im| ≤ B) (hr : 0 < r)
    {a y : σ → ℝ}
    (hgap : r * (∑ k, |(z k).re|) ≤ (coordinateFrequency z a - coordinateFrequency z y).re) :
    (1 + ‖coordinateFrequency z‖) *
      ‖Complex.exp (coordinateFrequency z y - coordinateFrequency z a)‖ ≤
        1 + Fintype.card σ * B + r⁻¹ := by
  let A : ℝ := ∑ k, |(z k).re|
  let C : ℝ := 1 + Fintype.card σ * B + r⁻¹
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 ≤ C := by positivity
  have hCr : 1 ≤ C * r := by
    dsimp [C]
    rw [add_mul, inv_mul_cancel₀ hr.ne']
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hr.le)
  have hnorm : 1 + ‖coordinateFrequency z‖ ≤ C * Real.exp (r * A) := by
    calc
      _ ≤ C + (C * r) * A := by
        have h := norm_coordinateFrequency_le z hz
        change ‖coordinateFrequency z‖ ≤ A + Fintype.card σ * B at h
        have hbase : 1 + Fintype.card σ * B ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr hr.le)
        linarith [mul_le_mul_of_nonneg_right hCr hA]
      _ = C * (r * A + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hC
  have he : ‖Complex.exp (coordinateFrequency z y - coordinateFrequency z a)‖ ≤
      Real.exp (-(r * A)) := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.sub_re]
    rw [Complex.sub_re] at hgap
    linarith
  calc
    _ ≤ (C * Real.exp (r * A)) * Real.exp (-(r * A)) :=
      mul_le_mul hnorm he (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Polynomial-exponential series on a real coordinate space are continuously
differentiable on an open set if they converge absolutely there, the polynomial
degrees are bounded, and the imaginary frequencies are bounded. -/
def PolynomialExponentialSeriesCOneStatement : Prop :=
  ∀ (σ : Type u) [Fintype σ] (ι : Type v) (p : ι → MvPolynomial σ ℂ) (z : ι → σ → ℂ)
    (d : ℕ) (B : ℝ), (∀ i, (p i).totalDegree ≤ d) → 0 ≤ B →
    (∀ i k, |(z i k).im| ≤ B) →
    ∀ s : Set (σ → ℝ), IsOpen s →
      let F (i : ι) (x : σ → ℝ) := (p i).eval (fun k => (x k : ℂ)) *
        Complex.exp (∑ k, z i k * (x k : ℂ))
      (∀ a ∈ s, Summable fun i => ‖F i a‖) →
      ContDiffOn ℝ 1 (fun x => ∑' i, F i x) s ∧
        ∀ x ∈ s, HasFDerivAt (fun y => ∑' i, F i y) (∑' i, fderiv ℝ (F i) x) x

theorem polynomialExponentialSeriesCOne : PolynomialExponentialSeriesCOneStatement.{u, v} := by
  classical
  intro σ _ ι p z d B hp hB hz s hs F hsumm
  let frequency (i : ι) := coordinateFrequency (z i)
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := by
    simpa only [F, coordinateFrequency_apply, frequency, realPolynomialValue] using
      (contDiff_realPolynomialValue (p i)).mul (frequency i).contDiff.cexp
  have local_smooth (x : σ → ℝ) (hx : x ∈ s) :
      ∃ (r : ℝ), 0 < r ∧ ball x r ⊆ s ∧
        ContDiffOn ℝ 1 (fun y => ∑' i, F i y) (ball x r) ∧
          ∀ y ∈ ball x r, HasFDerivAt (fun a => ∑' i, F i a) (∑' i, fderiv ℝ (F i) y) y := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    let r := ε / 4
    have hr : 0 < r := by positivity
    let U := ball x (r / 2)
    have hU : U ⊆ s := (ball_subset_ball (by dsimp [r]; linarith)).trans hsub
    let corner (b : σ → Bool) (k : σ) : ℝ := x k + if b k then 2 * r else -(2 * r)
    let V (b : σ → Bool) := ball (corner b) (r / 2)
    have hV (b : σ → Bool) : V b ⊆ s := by
      have hcorner : dist (corner b) x ≤ 2 * r := by
        rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro k
        by_cases h : b k <;> simp [corner, h, Real.norm_eq_abs, abs_of_nonneg hr.le]
      intro a ha
      apply hsub
      have h := (dist_triangle a (corner b) x).trans_lt
        (add_lt_add_of_lt_of_le (mem_ball.mp ha) hcorner)
      exact mem_ball.mpr (h.trans (by dsimp [r]; linarith))
    let sign (i : ι) (k : σ) : Bool := decide (0 ≤ (z i k).re)
    have hgap (i : ι) (a y : σ → ℝ) (ha : a ∈ V (sign i)) (hy : y ∈ U) :
        r * (∑ k, |(z i k).re|) ≤ (frequency i a - frequency i y).re := by
      rw [← map_sub, Finset.mul_sum]
      simp only [frequency, coordinateFrequency_apply, Complex.re_sum]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Pi.sub_apply]
      refine Finset.sum_le_sum fun k _ => ?_
      have hak : |a k - corner (sign i) k| < r / 2 := by
        have h := (norm_le_pi_norm (a - corner (sign i)) k).trans_lt
          (mem_ball_iff_norm.mp ha)
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
      have hyk : |y k - x k| < r / 2 := by
        have h := (norm_le_pi_norm (y - x) k).trans_lt (mem_ball_iff_norm.mp hy)
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
      by_cases h : 0 ≤ (z i k).re
      · simp only [abs_of_nonneg h]
        simp only [corner, sign, h, decide_true, ite_true] at hak
        have hge : r ≤ a k - y k := by linarith [(abs_lt.mp hak).1, (abs_lt.mp hyk).2]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hge h
      · have hk := le_of_not_ge h
        simp only [abs_of_nonpos hk]
        simp only [corner, sign, h, decide_false, Bool.false_eq_true, ite_false] at hak
        have hle : a k - y k ≤ -r := by linarith [(abs_lt.mp hak).2, (abs_lt.mp hyk).1]
        nlinarith [mul_le_mul_of_nonpos_left hle hk]
    have hinterp (b : σ → Bool) :
        ∃ (n : ℕ) (a : Fin n → σ → ℝ) (q : Fin n → MvPolynomial σ ℂ),
          (∀ j, a j ∈ V b) ∧
          ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ d →
            P = ∑ j, realPolynomialValue P (a j) • q j :=
      openSetPolynomialInterpolation σ d (V b) isOpen_ball
        ⟨corner b, mem_ball_self (by positivity)⟩
    choose n a q ha hq using hinterp
    have hpoly (b : σ → Bool) (j : Fin (n b)) :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U,
          ‖realPolynomialValue (q b j) y‖ ≤ M ∧
          ‖fderiv ℝ (realPolynomialValue (q b j)) y‖ ≤ M := by
      have hsmooth := contDiff_realPolynomialValue (q b j)
      have hcont := hsmooth.continuous.norm.add (hsmooth.continuous_fderiv (by simp)).norm
      obtain ⟨M, hM⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
      have h : ‖realPolynomialValue (q b j) y‖ + ‖fderiv ℝ (realPolynomialValue (q b j)) y‖ ≤
          max M 0 := le_abs_self _ |>.trans ((Real.norm_eq_abs _ ▸
        hM y (ball_subset_closedBall hy)).trans (le_max_left M 0))
      exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h,
        le_trans (le_add_of_nonneg_left (norm_nonneg _)) h⟩
    choose M hM hqbound using hpoly
    let C : ℝ := 1 + Fintype.card σ * B + r⁻¹
    have hC : 0 ≤ C := by positivity
    let g (i : ι) (b : σ → Bool) (j : Fin (n b)) (y : σ → ℝ) :=
      Complex.exp (frequency i y - frequency i (a b j))
    let D (i : ι) (b : σ → Bool) (j : Fin (n b)) (y : σ → ℝ) :=
      F i (a b j) • (realPolynomialValue (q b j) y • (g i b j y • frequency i) +
        g i b j y • fderiv ℝ (realPolynomialValue (q b j)) y)
    have hD (i : ι) (b : σ → Bool) (j : Fin (n b)) (y : σ → ℝ) :
        HasFDerivAt (fun w => F i (a b j) * (realPolynomialValue (q b j) w * g i b j w))
          (D i b j y) y := by
      have hq' := (contDiff_realPolynomialValue (q b j)).differentiable (by simp) y
      exact (hq'.hasFDerivAt.mul ((frequency i).hasFDerivAt.sub_const (frequency i (a b j))).cexp).const_mul _
    have hFsum (i : ι) (b : σ → Bool) :
        F i = fun y => ∑ j, F i (a b j) * (realPolynomialValue (q b j) y * g i b j y) := by
      funext y
      have hFi (w : σ → ℝ) :
          F i w = realPolynomialValue (p i) w * Complex.exp (frequency i w) := by
        simp only [F, realPolynomialValue, frequency, coordinateFrequency_apply]
      have hval := congrArg (fun P => realPolynomialValue P y) (hq b (p i) (hp i))
      simp only [realPolynomialValue, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C] at hval
      simp only [hFi, realPolynomialValue, hval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Complex.exp (frequency i y) = Complex.exp (frequency i (a b j)) * g i b j y := by
        dsimp only [g]
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    let bound (i : ι) (b : σ → Bool) (j : Fin (n b)) := C * M b j * ‖F i (a b j)‖
    have hbound_nonneg (i : ι) (b : σ → Bool) (j : Fin (n b)) : 0 ≤ bound i b j :=
      mul_nonneg (mul_nonneg hC (hM b j)) (norm_nonneg _)
    have hDquot (i : ι) (j : Fin (n (sign i))) (y : σ → ℝ) (hy : y ∈ U) :
        ‖D i (sign i) j y‖ ≤ bound i (sign i) j := by
      let b := sign i
      have he := exp_frequency_bound hB (hz i) hr (hgap i (a b j) y (ha b j) hy)
      obtain ⟨hq0, hq1⟩ := hqbound b j y hy
      calc
        _ ≤ ‖F i (a b j)‖ *
            (‖realPolynomialValue (q b j) y‖ * (‖g i b j y‖ * ‖frequency i‖) +
              ‖g i b j y‖ * ‖fderiv ℝ (realPolynomialValue (q b j)) y‖) := by
          dsimp only [D]
          rw [norm_smul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [norm_smul] using norm_add_le
            (realPolynomialValue (q b j) y • (g i b j y • frequency i))
            (g i b j y • fderiv ℝ (realPolynomialValue (q b j)) y)
        _ ≤ ‖F i (a b j)‖ *
            (M b j * (‖g i b j y‖ * ‖frequency i‖) + ‖g i b j y‖ * M b j) := by gcongr
        _ = ‖F i (a b j)‖ * M b j * ((1 + ‖frequency i‖) * ‖g i b j y‖) := by ring
        _ ≤ ‖F i (a b j)‖ * M b j * C :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (hM b j))
        _ = _ := by dsimp [bound, b]; ring
    let u (i : ι) : ℝ := ∑ b : σ → Bool, ∑ j, bound i b j
    have hu : Summable u := by
      refine summable_sum fun b _ => summable_sum fun j _ => ?_
      exact (hsumm _ (hV b (ha b j))).mul_left _
    have hDeriv (i : ι) (y : σ → ℝ) (hy : y ∈ U) : ‖fderiv ℝ (F i) y‖ ≤ u i := by
      rw [hFsum i (sign i), (HasFDerivAt.fun_sum fun j _ => hD i (sign i) j y).fderiv]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hDquot i j y hy)).trans ?_
      exact Finset.single_le_sum (f := fun b : σ → Bool => ∑ j, bound i b j)
        (fun b _ => Finset.sum_nonneg fun j _ => hbound_nonneg i b j) (Finset.mem_univ (sign i))
    have hder (y : σ → ℝ) (hy : y ∈ U) :
        HasFDerivAt (fun w => ∑' i, F i w) (∑' i, fderiv ℝ (F i) y) y :=
      hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball isPreconnected_ball
        (fun i y _ => ((hF i).differentiable (by simp) y).hasFDerivAt) hDeriv
        (mem_ball_self (by positivity) : x ∈ U) (hsumm x hx).of_norm hy
    have hcont : ContinuousOn (fun y => ∑' i, fderiv ℝ (F i) y) U :=
      (tendstoUniformlyOn_tsum hu hDeriv).continuousOn
        (Eventually.of_forall fun t => continuousOn_finsetSum t fun i _ =>
          ((hF i).continuous_fderiv (by simp)).continuousOn).frequently
    refine ⟨r / 2, by positivity, hU, ?_, hder⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcont.congr fun y hy => (hder y hy).fderiv
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨r, hr, _, hcd, _⟩ := local_smooth x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hcd.mono inter_subset_right⟩
  · intro x hx
    obtain ⟨r, hr, _, _, hder⟩ := local_smooth x hx
    exact hder x (mem_ball_self hr)

end Langlands.Analysis
