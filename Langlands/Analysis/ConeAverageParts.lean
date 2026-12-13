import Langlands.Analysis.ConeAverageDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Integration by parts for averages over regular directions -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff Pointwise

namespace Langlands.Analysis.ConeAverage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {K U : Set V} {φ f : V → ℂ}

private theorem by_parts (hK : IsCompact K) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ K) {t : ℝ} (ht : ∀ y ∈ K, t ^ 2 • y ∈ U)
    (v : V) : t ^ 2 • avg μ K φ (lineDerivWord [v] f) t =
      -avg μ K (fun y => fderiv ℝ φ y v) f t := by
  let L : V →L[ℝ] V := t ^ 2 • ContinuousLinearMap.id ℝ V
  let g := f ∘ L
  have hgo := hU.preimage L.continuous
  have hg : ContDiffOn ℝ ∞ g (L ⁻¹' U) := hf.comp L.contDiff.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨hd,hc⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen hgo).mp hg
  have hgK := hg.continuousOn.mono (show K ⊆ L ⁻¹' U from fun y hy => ht y hy)
  have hdK : ContinuousOn (fun y => fderiv ℝ g y v) K :=
    (hc.continuousOn.clm_apply continuousOn_const).mono (fun y hy => ht y hy)
  have hdφ : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' := (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) v).trans hs
  have hi {a b : V → ℂ} (ha : Continuous a) (hb : ContinuousOn b K) (h : tsupport a ⊆ K) :
      Integrable (fun y => a y * b y) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    · exact (ha.continuousOn.mul hb).integrableOn_compact hK
    · exact fun y hy => h (subset_tsupport a (left_ne_zero_of_mul (show a y * b y ≠ 0 from hy)))
  have E := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi hdφ hgK hs') (hi hφ.continuous hdK hs) (hi hφ.continuous hgK hs)
    (fun y _ => hφ.differentiable (by simp) y)
    (fun y hy => (hd y (ht y (hs hy))).differentiableAt (hgo.mem_nhds (ht y (hs hy))))
  have he {a b : V → ℂ} (h : tsupport a ⊆ K) :
      ∫ y in K, a y * b y ∂μ = ∫ y, a y * b y ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport a from mt (@h y) hy), zero_mul]
  rw [← he hs, ← he hs'] at E
  unfold avg
  rw [← integral_smul]
  refine Eq.trans ?_ E
  refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
  have hdF := (hf.contDiffAt (hU.mem_nhds (show t ^ 2 • y ∈ U from ht y hy))).differentiableAt (by simp)
  rw [lineDerivWord_singleton_of_differentiableAt hdF, show g = f ∘ L from rfl, fderiv_comp y (show DifferentiableAt ℝ f (L y) from hdF)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
  change _ = φ y * fderiv ℝ f (t ^ 2 • y) (t ^ 2 • v)
  rw [map_smul, mul_smul_comm]

/-- The order of the word and the Jacobian account for all powers lost in
bounding a weighted average by the integral of the function itself. -/
theorem avg_word_bound (hK : IsCompact K) (w : List V) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ K) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set V} {f : V → ℂ}, IsOpen U → ContDiffOn ℝ ∞ f U → ∀ t : ℝ, 0 < t →
        (∀ y ∈ K, t ^ 2 • y ∈ U) →
        (t ^ 2) ^ (w.length + Module.finrank ℝ V) * ‖avg μ K φ (lineDerivWord w f) t‖ ≤
          C * ∫ z in (t ^ 2) • K, ‖f z‖ ∂μ := by
  induction w generalizing φ with
  | nil =>
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro U f _ hf t ht htK
    have hb : ‖avg μ K φ f t‖ ≤ max C 0 * ∫ y in K, ‖f (t ^ 2 • y)‖ ∂μ := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le
      · apply ContinuousOn.integrableOn_compact hK
        exact continuousOn_const.mul (hf.continuousOn.comp
          (continuous_const.smul continuous_id).continuousOn htK).norm
      · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _)
    rw [Measure.setIntegral_comp_smul_of_pos μ (fun z => ‖f z‖) K (sq_pos_of_pos ht),
      smul_eq_mul, mul_left_comm] at hb
    simp only [List.length_nil, zero_add]
    exact (le_inv_mul_iff₀ (by positivity)).mp hb
  | cons v w ih =>
    obtain ⟨C,hC,H⟩ := ih ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := v))) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
    refine ⟨C,hC,?_⟩
    intro U f hU hf t ht htK
    have he := congrArg norm (by_parts μ hK hU (contDiffOn_lineDerivWord hU hf w) hφ hs htK v)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), norm_neg] at he
    rw [List.length_cons, Nat.add_right_comm, pow_succ, mul_assoc]
    exact le_trans (le_of_eq (congrArg ((t ^ 2) ^ (w.length + Module.finrank ℝ V) * ·) he))
      (H hU hf t ht htK)

end Langlands.Analysis.ConeAverage
