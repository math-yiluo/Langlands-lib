import Langlands.Analysis.QuadraticDilationBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Integration by parts on a conull open cone -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Analysis.QuadraticDilation
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

structure Cone (μ : Measure E) (S : Set E) (J : E →ₗ[ℝ] E) : Prop where
  op : IsOpen S
  full : ∀ᵐ x ∂μ, x ∈ S
  stable : ∀ x ∈ S, ∀ u v : ℝ, 0 < u → 0 < v → u • (x + J x) + v • (x - J x) ∈ S

variable {J : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma Cone.ray (h : Cone μ S J) {x} (hx : x ∈ S) {t : ℝ} (ht : 0 < t) : t • x ∈ S := by
  convert h.stable x hx _ _ (half_pos ht) (half_pos ht) using 1
  module

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma Cone.move (h : Cone μ S J) {x} (hx : x ∈ S) {v : ℝ} (hv : |v| < 1) : x + v • J x ∈ S := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hv
  convert h.stable x hx ((1+v)/2) ((1-v)/2) (by linarith) (by linarith) using 1
  module

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma Cone.meas (h : Cone μ S J) {f : E → ℂ} (hf : ContinuousOn f S) :
    AEStronglyMeasurable f μ := by
  simpa only [Measure.restrict_eq_self_of_ae_mem h.full] using
    hf.aestronglyMeasurable (μ := μ) h.op.measurableSet

def jac (J : E →ₗ[ℝ] E) (v : ℝ) := LinearMap.det (LinearMap.id + v • J)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma djac (J : E →ₗ[ℝ] E) : Differentiable ℝ (jac J) := by
  let b := Module.finBasis ℝ E
  unfold jac
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', map_add, map_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private lemma change (J : E →ₗ[ℝ] E) {f : E → ℂ} (hf : Integrable f μ) :
    HasDerivAt (fun v : ℝ => ∫ x, f (x + v • J x) ∂μ)
      (((deriv (fun v => (jac J v)⁻¹) 0 : ℝ) : ℂ) * ∫ x, f x ∂μ) 0 := by
  have hz : jac J 0 = 1 := by simp [jac]
  have hd := ((djac J 0).inv (by rw [hz]; norm_num)).hasDerivAt.ofReal_comp
  refine (hd.mul_const _).congr_of_eventuallyEq ?_
  filter_upwards [(djac J).continuous.continuousAt.eventually
    (lt_mem_nhds (show 0 < jac J 0 by rw [hz]; norm_num))] with v hv
  let A : E →ₗ[ℝ] E := LinearMap.id + v • J
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (f := A) hv.ne'
  have hm' : AEStronglyMeasurable f (μ.map A) := by
    rw [hm]
    exact hf.aestronglyMeasurable.smul_measure _
  change (∫ x, f (A x) ∂μ) = (↑((jac J v)⁻¹) : ℂ) * _
  rw [← integral_map A.continuous_of_finiteDimensional.aemeasurable hm', hm,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (show 0 < LinearMap.det A from hv)),
    Complex.real_smul]
  rfl

private lemma parts (h : Cone μ S J) {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f S)
    (hi : Integrable f μ) {R : ℝ} (hs : Supported R f)
    {C : ℝ} (hb : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ C) :
    (∫ x, X J f x ∂μ) = ((deriv (fun v => (jac J v)⁻¹) 0 : ℝ) : ℂ) * ∫ x, f x ∂μ := by
  let L := J.toContinuousLinearMap
  let V := {v : ℝ | |v| < 1 ∧ |v| * ‖L‖ < 1/2}
  have hv : V ∈ 𝓝 (0 : ℝ) := by
    have H : Continuous (fun v : ℝ => |v| * ‖L‖) := by fun_prop
    exact inter_mem (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num)))
      (H.continuousAt.eventually (gt_mem_nhds (by norm_num)))
  let F (v : ℝ) (x : E) := f (x + v • J x)
  let G (v : ℝ) (x : E) := fderiv ℝ f (x + v • J x) (J x)
  have hF : F 0 = f := by ext; simp [F]
  have hG : G 0 = X J f := by ext; simp [G, X]
  let K := closedBall (0 : E) (2*R)
  let b := K.indicator (fun x => C * ‖L x‖)
  have hbi : Integrable b μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((continuous_const.mul L.continuous.norm).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
  suffices H : HasDerivAt (fun v => ∫ x, F v x ∂μ) (∫ x, G 0 x ∂μ) 0 by
    rw [hG] at H
    exact H.unique (change J hi)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hv ?_
    (hF.symm ▸ hi) ?_ ?_ hbi ?_).2
  · filter_upwards [hv] with v hV
    apply h.meas
    exact hf.continuousOn.comp (continuous_id.add
      (continuous_const.smul J.continuous_of_finiteDimensional)).continuousOn
        (fun _ hx => h.move hx hV.1)
  · rw [hG]
    exact h.meas (smooth_X h.op hf J).continuousOn
  · filter_upwards [h.full] with x hx
    intro v hV
    by_cases hk : x ∈ K
    · rw [show b x = C * ‖L x‖ from indicator_of_mem hk _]
      exact ((fderiv ℝ f _).le_opNorm (J x)).trans
        (mul_le_mul_of_nonneg_right (hb _ (h.move hx hV.1)) (norm_nonneg _))
    · have hxr : 2*R < ‖x‖ := by simpa [K, mem_closedBall] using hk
      have hu : ‖v • J x‖ ≤ 1/2 * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (L.le_opNorm x) (abs_nonneg v)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hV.2.le (norm_nonneg _))
      have hy : R < ‖x + v • J x‖ := by
        have HH : ‖x‖ ≤ ‖x + v • J x‖ + ‖v • J x‖ := by
          simpa using norm_sub_le (x + v • J x) (v • J x)
        linarith
      have hz : f =ᶠ[𝓝 (x + v • J x)] fun _ => 0 :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hy)).mono hs
      simp [G, hz.fderiv_eq, b, hk]
  · filter_upwards [h.full] with x hx
    intro v hV
    have hd : HasDerivAt (fun t : ℝ => x + t • J x) (J x) v := by
      simpa using ((hasDerivAt_id' v).smul_const (J x)).const_add x
    exact ((hf.contDiffAt (h.op.mem_nhds (h.move hx hV.1))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt v hd

def weighted (μ : Measure E) (w a : E → ℂ) (s : ℝ) := ∫ x, w x * a (s • x) ∂μ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma supp_mul {a : E → ℂ} {R s : ℝ} (ha : Supported R a) (hs : 0 < s)
    (w : E → ℂ) : Supported (R/s) (fun x => w x * a (s • x)) := by
  intro x hx
  change w x * a (s • x) = 0
  rw [ha _ (by rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]; exact (div_lt_iff₀ hs).mp hx),
    mul_zero]

lemma integrable_mul (h : Cone μ S J) {a w : E → ℂ} {R s ε : ℝ} (ha : Supported R a)
    (hac : ContinuousOn a S) (hb : ∀ x ∈ S, ‖a x‖ ≤ ε) (hw : Continuous w) (hs : 0 < s) :
    Integrable (fun x => w x * a (s • x)) μ := by
  let K := closedBall (0 : E) (R/s)
  have hi : Integrable (K.indicator fun x => ‖w x‖ * ε) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hw.norm.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  refine hi.mono' (h.meas (hw.continuousOn.mul (hac.comp
    (continuous_const.smul continuous_id).continuousOn (fun _ hx => h.ray hx hs)))) ?_
  filter_upwards [h.full] with x hx
  by_cases hk : x ∈ K
  · rw [indicator_of_mem hk, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (h.ray hx hs)) (norm_nonneg _)
  · rw [indicator_of_notMem hk, show w x * a (s • x) = 0 from
      supp_mul ha hs w x (by simpa [K, mem_closedBall] using hk), norm_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma X_mul {x : E} {a b : E → ℂ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    X J (fun y => a y * b y) x = a x * X J b x + b x * X J a x := by
  simp [X, fderiv_fun_mul ha hb]

lemma weighted_parts (h : Cone μ S J) {a w : E → ℂ} {R s ε : ℝ} (ha : Supported R a)
    (hac : ContDiffOn ℝ ∞ a S) (he : 0 ≤ ε) (hb : Bounded S 1 ε a)
    (hw : ContDiff ℝ ∞ w) (hs : 0 < s) :
    weighted μ w (X J a) s + weighted μ (X J w) a s =
      ((deriv (fun v => (jac J v)⁻¹) 0 : ℝ) : ℂ) * weighted μ w a s := by
  let L : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have hd (x) (hx : x ∈ S) : DifferentiableAt ℝ a (L x) :=
    (hac.contDiffAt (h.op.mem_nhds (h.ray hx hs))).differentiableAt (by simp)
  have hX : ContDiff ℝ ∞ (X J w) :=
    contDiffOn_univ.mp (smooth_X isOpen_univ hw.contDiffOn J)
  have hi := integrable_mul h ha hac.continuousOn (fun _ hx => hb.val hx) hw.continuous hs
  have hi' := integrable_mul h ha hac.continuousOn (fun _ hx => hb.val hx) hX.continuous hs
  obtain ⟨A,hA,hA'⟩ := bound_X h.op R 0 J
  have hi'' := integrable_mul h (ha.X J) (smooth_X h.op hac J).continuousOn
    (fun _ hx => (hA' ha hac he hb).val hx) hw.continuous hs
  let f := fun x => w x * a (s • x)
  have hf : ContDiffOn ℝ ∞ f S := hw.contDiffOn.mul
    (hac.comp L.contDiff.contDiffOn (fun _ hx => h.ray hx hs))
  have hf' (x) (hx : x ∈ S) : fderiv ℝ f x =
      w x • (fderiv ℝ a (L x)).comp L + a (L x) • fderiv ℝ w x := by
    change fderiv ℝ (fun y => w y * (a ∘ L) y) x = _
    rw [fderiv_fun_mul (hw.differentiable (by simp) x) ((hd x hx).comp x L.differentiableAt),
      fderiv_comp x (hd x hx) L.differentiableAt, L.fderiv]
    rfl
  have hk := isCompact_closedBall (0 : E) (R/s)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  have hb' (x) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ |B| * (ε * ‖L‖) + ε * |D| := by
    by_cases hr : R/s < ‖x‖
    · have hz : f =ᶠ[𝓝 x] fun _ => 0 :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hr)).mono (supp_mul ha hs w)
      simp [hz.fderiv_eq]
      positivity
    have hx' : x ∈ closedBall (0 : E) (R/s) := by simpa [mem_closedBall] using le_of_not_gt hr
    rw [hf' _ hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hL : ‖fderiv ℝ a (L x)‖ ≤ ε := by
        rw [← norm_iteratedFDeriv_one]; exact hb 1 le_rfl _ (h.ray hx hs)
      rw [norm_smul]
      exact mul_le_mul ((hB x hx').trans (le_abs_self _))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul (hb.val (h.ray hx hs)) ((hD x hx').trans (le_abs_self _)) (norm_nonneg _) he
  unfold weighted
  rw [← integral_add hi'' hi', ← parts h hf hi (supp_mul ha hs w) hb']
  apply integral_congr_ae
  filter_upwards [h.full] with x hx
  simp only [X, hf' x hx, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, map_smul]
  simp [L, mul_comm]

end Langlands.Analysis.QuadraticDilation
