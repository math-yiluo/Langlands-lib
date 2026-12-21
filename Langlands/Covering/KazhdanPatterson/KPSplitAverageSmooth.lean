import Langlands.Covering.KazhdanPatterson.KPTraceSplitAverageTest
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Geometry.Manifold.LieGroupIntegrationByParts

/-! # Smoothness and support modulo the split centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology NNReal
open MeasureTheory Set

namespace Langlands.KazhdanPatterson
open Langlands.Geometry.Manifold Langlands.Global Langlands.Global.ArchimedeanGL
open AdelicBlockDeterminantCharacter

/-- Smooth averaging over a noncompact family of left translates with a
continuous height that tracks the translation parameter. -/
theorem kpSmooth_height_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (d : G → ℝ) (hd : Continuous d) (z : ℝ → G) (hz : Continuous z)
    (h : ∀ t g, d (z t * g) = t + d g) {f : G → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hc : HasCompactSupport f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun g => ∫ t : ℝ, f (z t * g)) := by
  let A := {a : G → ℂ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ a ∧ HasCompactSupport a}
  let step (X : GroupLieAlgebra 𝓘(ℝ, E) G) (a : A) : A :=
    ⟨_, contMDiff_groupDirectionalValue _ X a.property.1,
      HasCompactSupport.groupDirectionalValue X a.property.2⟩
  let F (a : A) (t : ℝ) (g : G) := a.val (z t * g)
  refine (contMDiff_integral_of_dominated_invariantDerivatives (μ := volume) (f := F) step
    (fun a t => a.property.1.comp contMDiff_mul_left)
    (fun a t X => funext (groupDirectionalValue_leftTranslation _ X (z t) a.val))
    (fun a g => (a.property.1.continuous.comp (hz.mul continuous_const)).aestronglyMeasurable)
    ?_).1 ⟨f, hf, hc⟩
  intro a g₀
  let J := Icc (d g₀ - 1) (d g₀ + 1)
  let S := (fun p : G × ℝ => d p.1 - p.2) '' (tsupport a.val ×ˢ J)
  have hS : IsCompact S := (a.property.2.prod (isCompact_Icc (a := d g₀ - 1)
    (b := d g₀ + 1))).image ((hd.comp continuous_fst).sub continuous_snd)
  obtain ⟨C, hC⟩ := a.property.2.exists_bound_of_continuousOn a.property.1.continuous.continuousOn
  refine ⟨d ⁻¹' J, hd.continuousAt (Icc_mem_nhds (by linarith) (by linarith)),
    S.indicator (fun _ => |C|), (integrableOn_const hS.measure_lt_top.ne).integrable_indicator
      hS.measurableSet, ?_⟩
  intro t g hg
  by_cases ht : z t * g ∈ tsupport a.val
  · have hm : t ∈ S := ⟨(z t * g, d g), ⟨ht, hg⟩, by simp [h]⟩
    rw [indicator_of_mem hm]
    exact (hC _ ht).trans (le_abs_self _)
  · simp only [F, image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem continuous_kpMeanLogDet : Continuous (kpMeanLogDet K n) :=
  (kpSplitLog.continuous.comp (infiniteDeterminantNorm K n).continuous).div_const _

theorem kpLogScalar_add (s t : ℝ) :
    kpLogScalar K n (s + t) = kpLogScalar K n s * kpLogScalar K n t := by
  have he (a b : ℝ) : PositiveRealTorus.expUnit (a+b) =
      PositiveRealTorus.expUnit a * PositiveRealTorus.expUnit b := by
    apply Units.ext
    apply NNReal.eq
    simp [Real.exp_add]
  rw [kpLogScalar, add_div, he, map_mul, map_mul]
  rfl

theorem kpLogScalar_zero : kpLogScalar K n 0 = 1 := by
  have h := kpLogScalar_add K n 0 0
  rw [add_zero] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

variable {K n}

theorem kpArchSplitAverage_scalar (k : SmoothCompactKernel K n) (s : ℝ)
    (g : InfiniteAdelicGL K n) :
    kpArchSplitAverage k (kpLogScalar K n s * g) = kpArchSplitAverage k g := by
  simpa only [kpArchSplitAverage, kpLogScalar_add, mul_assoc] using
    integral_add_right_eq_self (fun t => k.val.val (kpLogScalar K n t * g)) s

theorem smooth_kpArchSplitAverage (hn : 0 < n) (k : SmoothCompactKernel K n) :
    ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
      (fun x => kpArchSplitAverage k ((archimedeanGLCoordinates K n).symm x)) := by
  let e := archimedeanGLCoordinates K n
  let d := kpMeanLogDet K n ∘ e.symm
  let z := e ∘ kpLogScalar K n
  have h (t : ℝ) (g : ArchimedeanGL K n) : d (z t * g) = t + d g := by
    simp only [d, z, Function.comp_apply, map_mul, ContinuousMulEquiv.symm_apply_apply,
      kpMeanLogDet_scalar K n hn]
  have H := kpSmooth_height_average d ((continuous_kpMeanLogDet K n).comp e.symm.continuous)
    z (e.continuous.comp (continuous_kpLogScalar K n)) h k.val.property
    (k.property.comp_homeomorph e.symm.toHomeomorph)
  refine H.congr fun x => ?_
  simp only [kpArchSplitAverage, z, Function.comp_apply, map_mul,
    ContinuousMulEquiv.symm_apply_apply, e]

/-- A smooth kernel invariant under the positive split centre, with support
compact modulo that centre. The compact set meets every nonzero orbit. -/
structure IsKPSplitKernel (f : InfiniteAdelicGL K n → ℂ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
    (fun x => f ((archimedeanGLCoordinates K n).symm x))
  invariant : ∀ s g, f (kpLogScalar K n s * g) = f g
  compact : ∃ C : Set (InfiniteAdelicGL K n), IsCompact C ∧
    ∀ g, f g ≠ 0 → ∃ s, kpLogScalar K n s * g ∈ C

theorem isKPSplitKernel_average (hn : 0 < n) (k : SmoothCompactKernel K n) :
    IsKPSplitKernel (kpArchSplitAverage k) := by
  refine ⟨smooth_kpArchSplitAverage hn k, kpArchSplitAverage_scalar k,
    tsupport k.val.val, k.property, ?_⟩
  intro g hg
  by_contra! h
  exact hg ((integral_congr_ae (Filter.Eventually.of_forall
    (fun t => image_eq_zero_of_notMem_tsupport (h t)))).trans (integral_zero _ _))

namespace IsKPSplitKernel

variable {f l : InfiniteAdelicGL K n → ℂ}

theorem eq_of_height_zero (hn : 0 < n) (hf : IsKPSplitKernel f) (hl : IsKPSplitKernel l)
    (he : ∀ g, kpMeanLogDet K n g = 0 → f g = l g) : f = l := by
  funext g
  let s := -kpMeanLogDet K n g
  rw [← hf.invariant s g, ← hl.invariant s g]
  apply he
  rw [kpMeanLogDet_scalar K n hn, neg_add_cancel]

theorem compact_height_mul (hn : 0 < n) (hf : IsKPSplitKernel f) {w : ℝ → ℂ}
    (hw : HasCompactSupport w) : HasCompactSupport (fun g => w (kpMeanLogDet K n g) * f g) := by
  obtain ⟨C, hc, h⟩ := hf.compact
  let u (p : InfiniteAdelicGL K n × ℝ) := kpLogScalar K n (p.2 - kpMeanLogDet K n p.1) * p.1
  have hu : Continuous u := ((continuous_kpLogScalar K n).comp
    (continuous_snd.sub ((continuous_kpMeanLogDet K n).comp continuous_fst))).mul continuous_fst
  apply HasCompactSupport.of_support_subset_isCompact ((hc.prod hw).image hu)
  intro g hg
  obtain ⟨hwg, hfg⟩ := mul_ne_zero_iff.mp (show w (kpMeanLogDet K n g) * f g ≠ 0 from hg)
  obtain ⟨s, hs⟩ := h g hfg
  refine ⟨(kpLogScalar K n s * g, kpMeanLogDet K n g), ⟨hs, subset_tsupport _ hwg⟩, ?_⟩
  change kpLogScalar K n (_ - kpMeanLogDet K n (kpLogScalar K n s * g)) *
    (kpLogScalar K n s * g) = g
  rw [kpMeanLogDet_scalar K n hn, ← mul_assoc, ← kpLogScalar_add,
    show kpMeanLogDet K n g - (s + kpMeanLogDet K n g) + s = 0 by ring,
    kpLogScalar_zero, one_mul]

end IsKPSplitKernel
end Langlands.KazhdanPatterson
