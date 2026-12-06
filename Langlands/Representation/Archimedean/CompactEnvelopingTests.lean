import Langlands.Representation.Archimedean.RightKernelOperatorContinuity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Compact tests in a normed algebra model of a group -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Pointwise Topology

set_option autoImplicit false

namespace Langlands.Archimedean.CompactEnvelopingTests

variable {G B V : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedRing B] [NormedAlgebra ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {j : G →* B} {π : G →* (V →L[ℂ] V)} {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

/-- A smooth ambient function whose restriction to the group has compact support. -/
structure Kernel (j : G →* B) where
  toFun : B → ℂ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport (toFun ∘ j)

namespace Kernel

instance : Add (Kernel j) where
  add f k := ⟨fun b => f.toFun b + k.toFun b, f.smooth.add k.smooth, f.compact.add k.compact⟩

instance : SMul ℂ (Kernel j) where
  smul c f :=
    { toFun := fun b => c • f.toFun b
      smooth := f.smooth.const_smul c
      compact := f.compact.smul_left (f := fun _ : G => c) }

omit [CompleteSpace V] in
private theorem integrable_orbit (f : Kernel j) (hj : Continuous j)
    (hπ : IsContinuousRepresentation π) (x : V) :
    Integrable (fun g => f.toFun (j g) • π g x) μ := by
  have hx : Continuous (fun g => π g x) := hπ.comp (continuous_id.prodMk continuous_const)
  exact ((f.smooth.continuous.comp hj).smul hx).integrable_of_hasCompactSupport f.compact.smul_right

/-- Integrating a compact kernel against the orbit is a bounded linear operator. -/
def operator (f : Kernel j) (hj : Continuous j) (hπ : IsContinuousRepresentation π)
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] : V →L[ℂ] V := by
  let T : V →ₗ[ℂ] V :=
    { toFun := fun x => ∫ g, f.toFun (j g) • π g x ∂μ
      map_add' x y := by
        simp only [map_add, smul_add, integral_add (f.integrable_orbit hj hπ x)
          (f.integrable_orbit hj hπ y)]
      map_smul' c x := by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c, integral_smul] }
  refine T.mkContinuousOfExistsBound ?_
  obtain ⟨M, -, hM⟩ := hπ.exists_opNorm_le_of_isCompact f.compact
  have hi : Integrable (fun g => ‖f.toFun (j g)‖) μ :=
    (f.smooth.continuous.comp hj).norm.integrable_of_hasCompactSupport (f.compact.comp_left norm_zero)
  refine ⟨(∫ g, ‖f.toFun (j g)‖ ∂μ) * M, fun x => ?_⟩
  change ‖∫ g, f.toFun (j g) • π g x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ g, ‖f.toFun (j g)‖ * (M * ‖x‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      filter_upwards with g
      rw [norm_smul]
      by_cases hg : f.toFun (j g) = 0
      · simp [hg]
      · have hb := mul_le_mul_of_nonneg_right
          (hM g (subset_tsupport (f.toFun ∘ j) hg)) (norm_nonneg x)
        exact mul_le_mul_of_nonneg_left (((π g).le_opNorm x).trans hb) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_assoc]

@[simp]
theorem operator_apply (f : Kernel j) (hj : Continuous j) (hπ : IsContinuousRepresentation π)
    (x : V) :
    f.operator hj hπ μ x = ∫ g, f.toFun (j g) • π g x ∂μ :=
  rfl

@[simp]
theorem operator_add (f k : Kernel j) (hj : Continuous j) (hπ : IsContinuousRepresentation π) :
    (f + k).operator hj hπ μ = f.operator hj hπ μ + k.operator hj hπ μ := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [operator_apply, add_apply]
  change (∫ g, (f.toFun (j g) + k.toFun (j g)) • π g x ∂μ) = _
  simp only [add_smul, integral_add (f.integrable_orbit hj hπ x) (k.integrable_orbit hj hπ x)]

@[simp]
theorem operator_smul (c : ℂ) (f : Kernel j) (hj : Continuous j) (hπ : IsContinuousRepresentation π) :
    (c • f).operator hj hπ μ = c • f.operator hj hπ μ := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [operator_apply, smul_apply]
  change (∫ g, (c • f.toFun (j g)) • π g x ∂μ) = _
  simp only [smul_assoc, integral_smul]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem hasDerivAt_translate (f : Kernel j) {p : ℝ → G}
    (hp : ContDiff ℝ 1 (fun t => j (p t))) (t : ℝ) (g : G) :
    HasDerivAt (fun s => f.toFun (j (g * p s)))
      (fderiv ℝ f.toFun (j (g * p t)) (j g * deriv (fun s => j (p s)) t)) t := by
  simp only [map_mul]
  exact (f.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hp.differentiable (by simp) t).hasDerivAt).const_mul (j g))

variable [IsTopologicalGroup G]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem rightDerivative_tsupport_subset (f : Kernel j) (p : ℝ → G)
    (hp : Continuous p) (h0 : p 0 = 1) (hs : ContDiff ℝ 1 (fun t => j (p t))) :
    tsupport (fun g => fderiv ℝ f.toFun (j g) (j g * deriv (fun t => j (p t)) 0)) ⊆
      tsupport (f.toFun ∘ j) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro g hg
  by_contra hout
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), f.toFun (j (g * p t)) = 0 := by
    have hmul : Continuous (fun t => g * p t) := continuous_const.mul hp
    have hne : g * p 0 ∉ tsupport (f.toFun ∘ j) := by simpa only [h0, mul_one] using hout
    have h := hmul.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport (f.toFun ∘ j)).isOpen_compl.mem_nhds hne)
    filter_upwards [h] with t ht
    exact image_eq_zero_of_notMem_tsupport (f := f.toFun ∘ j) ht
  have hd := (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq he
  apply hg
  simpa only [h0, mul_one] using (f.hasDerivAt_translate hs 0 g).unique hd

/-- The derivative of right translation along a path through the group identity is again
a smooth ambient kernel. At points outside the support on the group it vanishes locally
along the path. -/
def rightDerivative (f : Kernel j) (p : ℝ → G) (hp : Continuous p) (h0 : p 0 = 1)
    (hs : ContDiff ℝ 1 (fun t => j (p t))) : Kernel j where
  toFun b := fderiv ℝ f.toFun b (b * deriv (fun s => j (p s)) 0)
  smooth :=
    (f.smooth.fderiv_right (by simp)).clm_apply (contDiff_id.mul contDiff_const)
  compact := f.compact.of_isClosed_subset (isClosed_tsupport _) (rightDerivative_tsupport_subset f p hp h0 hs)

variable [μ.IsMulRightInvariant]

private theorem operator_translate (f : Kernel j) (hj : Continuous j)
    (hπ : IsContinuousRepresentation π) (p : G) (x : V) :
    f.operator hj hπ μ (π p⁻¹ x) = ∫ g, f.toFun (j (g * p)) • π g x ∂μ := by
  rw [operator_apply, ← integral_mul_right_eq_self (fun g => f.toFun (j (g * p)) • π g x) p⁻¹]
  apply integral_congr_ae
  filter_upwards with g
  rw [inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

variable [T2Space G]

/-- Differentiate a translated orbit against a kernel by transferring the derivative to the
kernel. The kernel is translated through the inverse path, as dictated by right invariance
of the measure. -/
theorem operator_orbitDerivative (f : Kernel j) (hj : Continuous j)
    (hπ : IsContinuousRepresentation π) (p : ℝ → G) (hp : Continuous p) (h0 : p 0 = 1)
    (hs : ContDiff ℝ 1 (fun t => j (p t))) (x y : V)
    (hd : HasDerivAt (fun t => π (p t)⁻¹ x) y 0) :
    f.operator hj hπ μ y = (f.rightDerivative p hp h0 hs).operator hj hπ μ x := by
  let F : ℝ → G → V := fun t g => f.toFun (j (g * p t)) • π g x
  let F' : ℝ → G → V := fun t g =>
    fderiv ℝ f.toFun (j (g * p t)) (j g * deriv (fun s => j (p s)) t) • π g x
  let I := Icc (-1 : ℝ) 1
  let S := tsupport (f.toFun ∘ j) * (fun t => (p t)⁻¹) '' I
  have hS : IsCompact S := f.compact.mul (isCompact_Icc.image hp.inv)
  let ν := μ.restrict S
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hπx : Continuous (fun g => π g x) := hπ.comp (continuous_id.prodMk continuous_const)
  have hF (t : ℝ) : Integrable (F t) ν := by
    have hc : HasCompactSupport (fun g => f.toFun (j (g * p t))) :=
      f.compact.comp_homeomorph (Homeomorph.mulRight (p t))
    have hcont : Continuous (F t) :=
      (f.smooth.continuous.comp (hj.comp (continuous_id.mul continuous_const))).smul hπx
    exact (hcont.integrable_of_hasCompactSupport (μ := μ) hc.smul_right).restrict
  have hF' : Continuous (uncurry F') := by
    refine ((f.smooth.continuous_fderiv (by simp)).comp
      (hj.comp (continuous_snd.mul (hp.comp continuous_fst)))).clm_apply ?_ |>.smul
      (hπx.comp continuous_snd)
    exact (hj.comp continuous_snd).mul ((hs.continuous_deriv le_rfl).comp continuous_fst)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hF'.continuousOn
  have hI : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  let k := f.rightDerivative p hp h0 hs
  have heq (g : G) : F' 0 g = k.toFun (j g) • π g x := by
    simp only [F', h0, mul_one, k, rightDerivative]
  have hF'i : Integrable (F' 0) ν := by
    rw [show F' 0 = _ from funext heq]
    exact (k.integrable_orbit hj hπ x (μ := μ)).restrict
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (F' := F') (bound := fun _ => M) hI
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) (hF 0)
    hF'i.aestronglyMeasurable
    ((ae_restrict_iff' hS.isClosed.measurableSet).mpr
      (Eventually.of_forall fun g hg t ht => hM (t, g) ⟨ht, hg⟩))
    (integrable_const M) (Eventually.of_forall fun g t _ =>
      (f.hasDerivAt_translate hs t g).smul_const (π g x))).2
  have hFull (t : ℝ) (ht : t ∈ I) : (∫ g, F t g ∂ν) = ∫ g, F t g ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    have hz : f.toFun (j (g * p t)) = 0 := by
      by_contra hn
      exact hg (mem_mul.mpr ⟨g * p t, subset_tsupport _ hn, (p t)⁻¹, ⟨t, ht, rfl⟩, by simp⟩)
    simp only [F, hz, zero_smul]
  have hS0 : tsupport (f.toFun ∘ j) ⊆ S := by
    intro g hg
    exact mem_mul.mpr ⟨g, hg, (p 0)⁻¹, ⟨0, mem_of_mem_nhds hI, rfl⟩, by simp [h0]⟩
  have hFull' : (∫ g, F' 0 g ∂ν) = k.operator hj hπ μ x := by
    rw [operator_apply]
    simp only [heq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    have hsub : tsupport (k.toFun ∘ j) ⊆ tsupport (f.toFun ∘ j) := by
      exact rightDerivative_tsupport_subset f p hp h0 hs
    have hz := image_eq_zero_of_notMem_tsupport (fun hm => hg (hS0 (hsub hm)))
    simp only [Function.comp_apply] at hz
    rw [hz, zero_smul]
  rw [hFull'] at hDiff
  let hop := (f.operator hj hπ μ).restrictScalars ℝ
  have hd' : HasDerivAt (fun t => f.operator hj hπ μ (π (p t)⁻¹ x))
      (f.operator hj hπ μ y) 0 := by
    simpa only [hop, Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
      hop.hasFDerivAt.comp_hasDerivAt 0 hd
  apply hd'.unique
  apply hDiff.congr_of_eventuallyEq
  filter_upwards [hI] with t ht
  exact (f.operator_translate hj hπ (p t) x).trans (hFull t ht).symm

end Kernel

open Metric Topology in
/-- On a closed subgroup of the units of a finite-dimensional algebra, compact tests
separate vectors. An ambient bump in a small ball about the identity averages the orbit
arbitrarily close to its initial value after division by the mass of the bump. -/
theorem eq_zero_of_all_operators [CompleteSpace B] [FiniteDimensional ℝ B]
    [μ.IsOpenPosMeasure] (jU : G →* Bˣ) (hjU : IsClosedEmbedding jU)
    (hπ : IsContinuousRepresentation π) (x : V)
    (hx : ∀ f : Kernel ((Units.coeHom B).comp jU),
      f.operator (Units.continuous_val.comp hjU.continuous) hπ μ x = 0) : x = 0 := by
  by_contra hn
  let j := (Units.coeHom B).comp jU
  have hj : Continuous j := Units.continuous_val.comp hjU.continuous
  have hJ : IsEmbedding j := Units.isOpenEmbedding_val.isEmbedding.comp hjU.isEmbedding
  have hxπ : Continuous (fun g => π g x) := hπ.comp (continuous_id.prodMk continuous_const)
  let U : Set G := {g | ‖π g x - x‖ < ‖x‖ / 2}
  have hU : U ∈ 𝓝 (1 : G) := by
    have hcont : Continuous (fun g => ‖π g x - x‖) := (hxπ.sub continuous_const).norm
    apply (isOpen_lt hcont continuous_const).mem_nhds
    simpa [U] using half_pos (norm_pos_iff.mpr hn)
  rw [hJ.isInducing.nhds_eq_comap, map_one] at hU
  obtain ⟨Ω, hΩ, hpre⟩ := Filter.mem_comap.mp hU
  have hunit : range (Units.val : Bˣ → B) ∈ 𝓝 (1 : B) :=
    Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, rfl⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.mem_nhds_iff.mp (inter_mem hΩ hunit)
  let κ : ContDiffBump (1 : B) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let w : G → ℝ := κ ∘ j
  have hball : closedBall (1 : B) κ.rOut ⊆ Ω ∩ range (Units.val : Bˣ → B) :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  have hK : IsCompact (j ⁻¹' closedBall (1 : B) κ.rOut) :=
    hjU.isCompact_preimage (Units.isOpenEmbedding_val.isInducing.isCompact_preimage'
      (isCompact_closedBall _ _) (hball.trans inter_subset_right))
  have hts : tsupport w ⊆ j ⁻¹' closedBall (1 : B) κ.rOut := by
    apply closure_minimal _ (isClosed_closedBall.preimage hj)
    rw [support_comp_eq_preimage, κ.support_eq]
    exact preimage_mono ball_subset_closedBall
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hts
  let f : Kernel j :=
    ⟨fun b => κ b, Complex.ofRealCLM.contDiff.comp κ.contDiff, hwc.comp_left Complex.ofReal_zero⟩
  have hw : Integrable w μ := (κ.continuous.comp hj).integrable_of_hasCompactSupport hwc
  have hwnonneg (g : G) : 0 ≤ w g := κ.nonneg
  have hpos : 0 < ∫ g, w g ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hwnonneg hw]
    change 0 < μ (support ((⇑κ) ∘ j))
    rw [support_comp_eq_preimage, κ.support_eq]
    exact (isOpen_ball.preimage hj).measure_pos μ ⟨1, by simpa using κ.rOut_pos⟩
  have hsmul (g : G) : f.toFun (j g) • π g x = w g • π g x :=
    algebraMap_smul ℂ (w g) (π g x)
  have hi : Integrable (fun g => w g • π g x) μ := by
    simp_rw [← hsmul]
    exact f.integrable_orbit hj hπ x
  have heq : -(∫ g, w g ∂μ) • x = ∫ g, w g • (π g x - x) ∂μ := by
    have hzero : f.operator hj hπ μ x = 0 := hx f
    simp only [Kernel.operator_apply, hsmul] at hzero
    simp only [smul_sub, integral_sub hi (hw.smul_const x), integral_smul_const, hzero,
      zero_sub, neg_smul]
  have hnrm : ‖-(∫ g, w g ∂μ) • x‖ ≤ (∫ g, w g ∂μ) * (‖x‖ / 2) := by
    rw [heq, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hw.mul_const _)
    filter_upwards with g
    rw [norm_smul, Real.norm_of_nonneg (hwnonneg g)]
    by_cases hg : w g = 0
    · simp [hg]
    · have hgu : g ∈ U := hpre (hball (hts (subset_tsupport w hg))).1
      exact mul_le_mul_of_nonneg_left hgu.le (hwnonneg g)
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hpos.le] at hnrm
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (half_lt_self (norm_pos_iff.mpr hn)) hpos)) hnrm

end Langlands.Archimedean.CompactEnvelopingTests
