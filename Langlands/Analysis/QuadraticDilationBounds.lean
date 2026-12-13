import Langlands.Analysis.DilationDifference
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-! # Dilation differences along rays and bounds for the linear vector field -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Analysis.QuadraticDilation
open Set Filter MeasureTheory
open scoped ContDiff Topology

private def scaled (m k : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)^k * dilationDifference m (fun s => (s : ℂ)⁻¹ ^ k * f s) t

private lemma scaled_succ (m k : ℕ) (f : ℝ → ℂ) {t : ℝ} (_ht : 0 < t) :
    scaled (m+1) k f t = (2^(m+1) * scaled m k f t - 2^k * scaled m k f (t/2)) /
      (2^(m+1)-1) := by
  have h : (2 : ℂ)^k * (↑(t/2) : ℂ)^k = (t : ℂ)^k := by
    rw [← mul_pow, Complex.ofReal_div, Complex.ofReal_ofNat, mul_div_cancel₀ _ (by norm_num)]
  simp only [scaled, dilationDifference, ← mul_assoc, h]
  ring

private lemma scaled_deriv (m k : ℕ) {f g : ℝ → ℂ}
    (hf : ∀ s, 0 < s → HasDerivAt f (g s) s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaled m (k+1) f) (scaled m k g t) t := by
  induction m generalizing t with
  | zero =>
    have he (j : ℕ) (a : ℝ → ℂ) {s : ℝ} (hs : 0 < s) : scaled 0 j a s = a s := by
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      simp [scaled, dilationDifference, hs']
    rw [he _ _ ht]
    exact (hf _ ht).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun _ hs => he _ _ hs)
  | succ m ih =>
    rw [scaled_succ _ _ _ ht]
    have hh := (ih (half_pos ht)).scomp t ((hasDerivAt_id' t).div_const 2)
    have hd := (((ih ht).const_mul ((2 : ℂ)^(m+1))).sub
      (hh.const_mul ((2 : ℂ)^(k+1)))).div_const ((2 : ℂ)^(m+1)-1)
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hd
    refine HasDerivAt.congr_of_eventuallyEq ?_ ((lt_mem_nhds ht).mono fun _ hs =>
      scaled_succ m (k+1) f hs)
    convert hd using 1
    · rfl
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

def Bounded (S : Set E) (N : ℕ) (ε : ℝ) (a : E → ℂ) : Prop :=
  ∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j a x‖ ≤ ε

lemma Bounded.val {a : E → ℂ} {n : ℕ} {ε : ℝ} (h : Bounded S n ε a) {x} (hx : x ∈ S) :
    ‖a x‖ ≤ ε := by simpa using h 0 (Nat.zero_le _) x hx

private lemma scaled_bound (ho : IsOpen S) (n : ℕ) {x : E}
    (hx : ∀ s : ℝ, 0 < s → s • x ∈ S) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a S)
    {ε : ℝ} (he : 0 ≤ ε) (hb : Bounded S n ε a) {t : ℝ} (ht : 0 < t) :
    ‖scaled n n (fun s => a (s • x)) t‖ ≤ t^n * ‖x‖^n * ε := by
  induction n generalizing a ε t with
  | zero => simpa [scaled, dilationDifference] using hb.val (hx _ ht)
  | succ n ih =>
    let b := fun y => fderiv ℝ a y x
    have hd := ha.fderiv_of_isOpen ho (m := ∞) (by simp)
    have hb' : Bounded S n (‖x‖ * ε) b := by
      intro j hj y hy
      refine (norm_iteratedFDeriv_clm_apply_const (c := x)
        (hd.contDiffAt (ho.mem_nhds hy)) (n := j) (by simp)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hb _ (Nat.succ_le_succ hj) y hy) (norm_nonneg _)
    have hder (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r : ℝ => a (r • x)) (b (s • x)) s := by
      have H : HasDerivAt (fun r : ℝ => r • x) x s := by
        simpa using (hasDerivAt_id' s).smul_const x
      exact ((ha.contDiffAt (ho.mem_nhds (hx s hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s H
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := t/2) (b := t)
      (fun r hr => (scaled_deriv n n hder ((half_pos ht).trans_le hr.1)).hasDerivWithinAt)
      (C := t^n * ‖x‖^n * (‖x‖ * ε)) (fun r hr => by
        have hr' := (half_pos ht).trans_le hr.1
        refine (ih (hd.clm_apply contDiffOn_const) (by positivity) hb' hr').trans ?_
        gcongr
        exact hr.2.le) t (right_mem_Icc.mpr (half_le_self ht.le))
    have hp : (2 : ℝ) ≤ 2^(n+1) := le_self_pow₀ (by norm_num) (by omega)
    rw [scaled_succ _ _ _ ht, ← mul_sub, norm_div, norm_mul,
      show ‖(2 : ℂ)^(n+1) - 1‖ = (2 : ℝ)^(n+1)-1 by
        simpa [Real.norm_of_nonneg (show (0:ℝ) ≤ 2^(n+1)-1 by linarith)] using Complex.norm_real (2^(n+1)-1)]
    rw [norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, div_le_iff₀ (by linarith)]
    refine (mul_le_mul_of_nonneg_left hmv (by positivity : 0 ≤ (2 : ℝ)^(n+1))).trans ?_
    have h := mul_nonneg (show 0 ≤ t^(n+1)*‖x‖^(n+1)*ε by positivity) (sub_nonneg.mpr hp)
    simp only [pow_succ] at h ⊢
    linarith only [h]

lemma difference_bound (ho : IsOpen S) (n : ℕ) {x : E}
    (hx : ∀ s : ℝ, 0 < s → s • x ∈ S) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a S)
    {ε : ℝ} (he : 0 ≤ ε) (hb : Bounded S n ε a) {t : ℝ} (ht : 0 < t) :
    ‖dilationDifference n (fun s => (s : ℂ)⁻¹ ^ n * a (s • x)) t‖ ≤ ‖x‖^n * ε := by
  have h := scaled_bound ho n hx ha he hb ht
  rw [scaled, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_assoc (t^n)] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < t^n)

variable [FiniteDimensional ℝ E]

def X (J : E →ₗ[ℝ] E) (a : E → ℂ) (x : E) := fderiv ℝ a x (J x)

def Supported (R : ℝ) (a : E → ℂ) := ∀ x, R < ‖x‖ → a x = 0

omit [FiniteDimensional ℝ E] in
lemma Supported.X {R : ℝ} {a : E → ℂ} (ha : Supported R a) (J : E →ₗ[ℝ] E) :
    Supported R (X J a) := by
  intro x hx
  have h : a =ᶠ[𝓝 x] fun _ => 0 := (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono ha
  simp [QuadraticDilation.X, h.fderiv_eq]

lemma smooth_X (ho : IsOpen S) {a : E → ℂ} (ha : ContDiffOn ℝ ∞ a S) (J : E →ₗ[ℝ] E) :
    ContDiffOn ℝ ∞ (X J a) S :=
  (ha.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply J.toContinuousLinearMap.contDiff.contDiffOn

lemma bound_X (ho : IsOpen S) (R : ℝ) (N : ℕ) (J : E →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : E → ℂ}, Supported R a → ContDiffOn ℝ ∞ a S →
      ∀ {ε}, 0 ≤ ε → Bounded S (N+1) ε a → Bounded S N (C*ε) (X J a) := by
  let F (j : ℕ) (x : E) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
    ‖iteratedFDeriv ℝ (j-i) J x‖
  have hc (j) : Continuous (F j) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (J.toContinuousLinearMap.contDiff (n := ∞) |>.continuous_iteratedFDeriv
      (m := j-i) (by simp)).norm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (continuous_finsetSum (Finset.range (N+1)) (fun j _ => hc j)).continuousOn
  refine ⟨|C|+1, by positivity, ?_⟩
  intro a hs ha ε he hb j hj x hx
  by_cases hr : R < ‖x‖
  · have h : X J a =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono (hs.X J)
    rw [(h.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    simp [mul_nonneg (by positivity : 0 ≤ |C|+1) he]
  have hcx : F j x ≤ |C|+1 := by
    have H := hC x (by simpa [Metric.mem_closedBall] using le_of_not_gt hr)
    simp only [Real.norm_eq_abs] at H
    exact (Finset.single_le_sum (f := fun i => F i x)
      (fun i _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        ((le_abs_self _).trans (H.trans (by linarith [le_abs_self C])))
  have hd := ha.fderiv_of_isOpen ho (m := ∞) (by simp)
  have H := norm_iteratedFDerivWithin_clm_apply hd
    (show ContDiffOn ℝ ∞ J S from J.toContinuousLinearMap.contDiff.contDiffOn)
    ho.uniqueDiffOn hx (n := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j ho hx] at H
  simp_rw [fun i => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fderiv ℝ a) i ho hx,
    fun i => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := ⇑J) i ho hx, norm_iteratedFDeriv_fderiv] at H
  refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcx he))
  unfold F
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have H' := hb (i+1) (by omega) x hx
  calc
    _ ≤ (j.choose i : ℝ) * ε * ‖iteratedFDeriv ℝ (j-i) J x‖ := by gcongr
    _ = _ := by ring

end Langlands.Analysis.QuadraticDilation
