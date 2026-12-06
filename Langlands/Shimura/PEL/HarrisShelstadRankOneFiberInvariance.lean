import Langlands.Shimura.PEL.HarrisShelstadRankOneFiber
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-! # Invariance of the rank-one discriminant fiber measures -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

/-- Every volume-preserving symmetry of a rank-one quadratic form preserves each
of its Lebesgue fiber measures. -/
def HarrisShelstadRankOneFiberInvarianceStatement : Prop :=
  ∀ ε : ℝ, ε ^ 2 = 1 → ∀ L : (ℝ × ℂ) ≃ₜ (ℝ × ℂ),
    MeasurePreserving L volume volume →
    (∀ p, rankOneQuadraticForm ε (L p) = rankOneQuadraticForm ε p) →
    ∀ s : ℝ, MeasurePreserving L (rankOneFiberMeasure ε s) (rankOneFiberMeasure ε s)

private def fiberDomain (ε s : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ | 0 < ε * (s - x ^ 2)} ×ˢ Ioo (-π) π

private theorem measurableSet_fiberDomain (ε s : ℝ) : MeasurableSet (fiberDomain ε s) :=
  (measurableSet_lt measurable_const (by fun_prop)).prod measurableSet_Ioo

private theorem continuous_fiberPoint (ε s : ℝ) : Continuous (rankOneFiberPoint ε s) :=
  (continuous_rankOneFiberPoint ε).comp (continuous_const.prodMk continuous_id)

theorem continuous_rankOneQuadraticForm (ε : ℝ) : Continuous (rankOneQuadraticForm ε) :=
  (continuous_fst.pow 2).add (continuous_const.mul
    (Complex.continuous_normSq.comp continuous_snd))

instance rankOneFiberMeasure_isFiniteMeasureOnCompacts (ε s : ℝ) :
    IsFiniteMeasureOnCompacts (rankOneFiberMeasure ε s) where
  lt_top_of_isCompact {K} hK := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image continuous_fst.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image continuous_fst.continuousOn
    have hF := (continuous_fiberPoint ε s).measurable
    rw [rankOneFiberMeasure, Measure.smul_apply, Measure.map_apply hF hK.isClosed.measurableSet,
      Measure.restrict_apply (hF hK.isClosed.measurableSet)]
    change (2 : ℝ≥0∞)⁻¹ * volume (rankOneFiberPoint ε s ⁻¹' K ∩ fiberDomain ε s) < ∞
    have hsubset :
        rankOneFiberPoint ε s ⁻¹' K ∩ fiberDomain ε s ⊆ Icc a b ×ˢ Icc (-π) π := by
      intro p hp
      have hmem : p.1 ∈ Prod.fst '' K := ⟨_, hp.1, rfl⟩
      exact ⟨⟨ha hmem, hb hmem⟩, Ioo_subset_Icc_self hp.2.2⟩
    exact ENNReal.mul_lt_top (by simp)
      ((measure_mono hsubset).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

theorem rankOneQuadraticForm_ae_eq (ε s : ℝ) (hε : ε ^ 2 = 1) :
    ∀ᵐ p ∂rankOneFiberMeasure ε s, rankOneQuadraticForm ε p = s := by
  unfold rankOneFiberMeasure
  apply Measure.ae_smul_measure
  rw [ae_map_iff (continuous_fiberPoint ε s).measurable.aemeasurable
    (measurableSet_eq_fun (continuous_rankOneQuadraticForm ε).measurable measurable_const)]
  filter_upwards [ae_restrict_mem (measurableSet_fiberDomain ε s)] with p hp
  exact rankOneQuadraticForm_fiberPoint ε s p hε (le_of_lt hp.1)

private theorem setLIntegral_rankOneFiber (ε : ℝ) (hε : ε ^ 2 = 1)
    {f : ℝ × ℂ → ℝ≥0∞} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ p in rankOneQuadraticForm ε ⁻¹' S, f p) =
      ∫⁻ s in S, ∫⁻ p, f p ∂rankOneFiberMeasure ε s := by
  have hQ := hS.preimage (continuous_rankOneQuadraticForm ε).measurable
  rw [← lintegral_indicator hQ, ← lintegral_indicator hS,
    harrisShelstadRankOneFiber ε hε _ (hf.indicator hQ)]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ S
  · rw [indicator_of_mem hs]
    apply lintegral_congr_ae
    filter_upwards [rankOneQuadraticForm_ae_eq ε s hε] with p hp
    exact indicator_of_mem (show p ∈ rankOneQuadraticForm ε ⁻¹' S by
      change rankOneQuadraticForm ε p ∈ S
      rwa [hp]) f
  · rw [indicator_of_notMem hs, ← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [rankOneQuadraticForm_ae_eq ε s hε] with p hp
    exact indicator_of_notMem (show p ∉ rankOneQuadraticForm ε ⁻¹' S by
      change rankOneQuadraticForm ε p ∉ S
      rwa [hp]) f

private theorem ae_sq_ne (s : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 ≠ s := by
  have avoid (a : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ a := by
    change ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure ℝ), p.1 ≠ a
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ a} :=
      (measurableSet_eq_fun measurable_fst (measurable_const (a := a))).compl
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [(volume : Measure ℝ).ae_ne a] with x hx
    exact Eventually.of_forall fun _ => hx
  filter_upwards [avoid (Real.sqrt s), avoid (-Real.sqrt s)] with p hp hn heq
  have hs : 0 ≤ s := (sq_nonneg p.1).trans_eq heq
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans (Real.sq_sqrt hs).symm)).elim hp hn

/-- Compactly supported continuous tests give continuous integrals in the level. -/
theorem continuous_integral_rankOneFiber (ε : ℝ) (hε : ε ^ 2 = 1)
    {f : ℝ × ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (fun s => ∫ p, f p ∂rankOneFiberMeasure ε s) := by
  let F (s : ℝ) : ℝ × ℝ → ℝ := (fiberDomain ε s).indicator (f ∘ rankOneFiberPoint ε s)
  have hrecast (s : ℝ) :
      (∫ p, f p ∂rankOneFiberMeasure ε s) =
        ((2 : ℝ≥0∞)⁻¹).toReal * ∫ p, F s p := by
    rw [rankOneFiberMeasure, integral_smul_measure,
      integral_map (continuous_fiberPoint ε s).measurable.aemeasurable
        hf.measurable.aestronglyMeasurable, integral_indicator (measurableSet_fiberDomain ε s)]
    rfl
  simp_rw [hrecast]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun s => ?_)
  obtain ⟨K, hK, hfK⟩ := exists_compact_iff_hasCompactSupport.mpr hfc
  obtain ⟨a, ha⟩ := hK.bddBelow_image continuous_fst.continuousOn
  obtain ⟨b, hb⟩ := hK.bddAbove_image continuous_fst.continuousOn
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  let box : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-π) π
  let bound : ℝ × ℝ → ℝ := box.indicator fun _ => max C 0
  have hkbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hint : Integrable bound :=
    (integrableOn_const hkbox.measure_ne_top).integrable_indicator hkbox.isClosed.measurableSet
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((hf.comp (continuous_fiberPoint ε t)).measurable.indicator
      (measurableSet_fiberDomain ε t)).aestronglyMeasurable
  have hbound (t : ℝ) (p : ℝ × ℝ) : ‖F t p‖ ≤ bound p := by
    have hpos : 0 ≤ bound p := indicator_nonneg (fun _ _ => le_max_right C 0) p
    by_cases hpt : p ∈ fiberDomain ε t
    · simp only [F, indicator_of_mem hpt]
      by_cases hpK : rankOneFiberPoint ε t p ∈ K
      · have hx : p.1 ∈ Prod.fst '' K := ⟨_, hpK, rfl⟩
        have hpbox : p ∈ box := ⟨⟨ha hx, hb hx⟩, Ioo_subset_Icc_self hpt.2⟩
        simp only [bound, indicator_of_mem hpbox, comp_apply]
        exact (hC ⟨_, hpK, rfl⟩).trans (le_max_left _ _)
      · simp only [comp_apply, hfK _ hpK, norm_zero]
        exact hpos
    · simp only [F, indicator_of_notMem hpt, norm_zero]
      exact hpos
  have hε₀ : ε ≠ 0 := by
    intro h
    simp [h] at hε
  change Tendsto (fun t => ∫ p, F t p) (𝓝 s) (𝓝 (∫ p, F s p))
  apply tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas) (Eventually.of_forall fun t => Eventually.of_forall (hbound t)) hint
  filter_upwards [ae_sq_ne s] with p hp
  have hcont : Continuous fun t : ℝ => ε * (t - p.1 ^ 2) := by fun_prop
  have hne : ε * (s - p.1 ^ 2) ≠ 0 := mul_ne_zero hε₀ (sub_ne_zero.mpr hp.symm)
  by_cases hθ : p.2 ∈ Ioo (-π) π
  · rcases lt_or_gt_of_ne hne with hn | hp'
    · have hnot (t : ℝ) (ht : ε * (t - p.1 ^ 2) < 0) : F t p = 0 :=
        indicator_of_notMem (fun h => ht.not_gt h.1) _
      rw [hnot s hn]
      apply tendsto_const_nhds.congr'
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hn)] with t ht
      exact (hnot t ht).symm
    · have hval (t : ℝ) (ht : 0 < ε * (t - p.1 ^ 2)) : F t p = f (rankOneFiberPoint ε t p) :=
        indicator_of_mem (show p ∈ fiberDomain ε t from ⟨ht, hθ⟩) _
      have hcurve : Continuous fun t : ℝ => f (rankOneFiberPoint ε t p) :=
        hf.comp ((continuous_rankOneFiberPoint ε).comp (continuous_id.prodMk continuous_const))
      rw [hval s hp']
      apply hcurve.continuousAt.tendsto.congr'
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hp')] with t ht
      exact (hval t ht).symm
  · have hzero (t : ℝ) : F t p = 0 := indicator_of_notMem (fun h => hθ h.2) _
    simp only [hzero]
    exact tendsto_const_nhds

theorem harrisShelstadRankOneFiberInvariance : HarrisShelstadRankOneFiberInvarianceStatement := by
  intro ε hε L hL hq s
  refine ⟨hL.measurable, ?_⟩
  have : IsFiniteMeasureOnCompacts (Measure.map L (rankOneFiberMeasure ε s)) :=
    ⟨fun K hK => by
      rw [Measure.map_apply hL.measurable hK.isClosed.measurableSet]
      exact (L.isCompact_preimage.mpr hK).measure_lt_top⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  let g : ℝ × ℂ → ℝ := f.toReal
  let F : ℝ × ℂ → ℝ≥0∞ := ENNReal.ofReal ∘ g
  have hg : Continuous g := f.toReal.continuous
  have hgc : HasCompactSupport g := f.toReal.hasCompactSupport
  have hgn (p : ℝ × ℂ) : 0 ≤ g p := f.toReal_nonneg p
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hg.measurable
  have hgL : Continuous (fun p => g (L p)) := hg.comp L.continuous
  have hFL : Measurable (fun p => F (L p)) := hF.comp hL.measurable
  have hgcL : HasCompactSupport (g ∘ L) := hgc.comp_isClosedEmbedding L.isClosedEmbedding
  have hc := continuous_integral_rankOneFiber ε hε hg hgc
  have hcL := continuous_integral_rankOneFiber ε hε hgL hgcL
  have hrepr (t : ℝ) :
      (∫⁻ p, F p ∂rankOneFiberMeasure ε t) =
        ENNReal.ofReal (∫ p, g p ∂rankOneFiberMeasure ε t) :=
    (ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_hasCompactSupport hgc)
      (Eventually.of_forall hgn)).symm
  have hreprL (t : ℝ) :
      (∫⁻ p, F (L p) ∂rankOneFiberMeasure ε t) =
        ENNReal.ofReal (∫ p, g (L p) ∂rankOneFiberMeasure ε t) :=
    (ofReal_integral_eq_lintegral_ofReal (hgL.integrable_of_hasCompactSupport hgcL)
      (Eventually.of_forall fun p => hgn (L p))).symm
  have hae : (fun t => ∫⁻ p, F (L p) ∂rankOneFiberMeasure ε t) =ᵐ[volume]
      (fun t => ∫⁻ p, F p ∂rankOneFiberMeasure ε t) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ?_ ?_ ?_
    · simp_rw [hreprL]
      exact ENNReal.measurable_ofReal.comp hcL.measurable
    · simp_rw [hrepr]
      exact ENNReal.measurable_ofReal.comp hc.measurable
    · intro S hS _
      rw [← setLIntegral_rankOneFiber ε hε hFL hS,
        ← setLIntegral_rankOneFiber ε hε hF hS,
        ← lintegral_indicator (hS.preimage (continuous_rankOneQuadraticForm ε).measurable),
        ← lintegral_indicator (hS.preimage (continuous_rankOneQuadraticForm ε).measurable)]
      have hmeas := hF.indicator (hS.preimage (continuous_rankOneQuadraticForm ε).measurable)
      rw [← hL.lintegral_comp hmeas]
      apply lintegral_congr
      intro p
      by_cases hp : rankOneQuadraticForm ε p ∈ S <;> simp [hq, hp]
  have hae' : (fun t => ∫ p, g (L p) ∂rankOneFiberMeasure ε t) =ᵐ[volume]
      (fun t => ∫ p, g p ∂rankOneFiberMeasure ε t) := by
    filter_upwards [hae] with t ht
    change (∫⁻ p, F (L p) ∂rankOneFiberMeasure ε t) =
      (∫⁻ p, F p ∂rankOneFiberMeasure ε t) at ht
    rw [hreprL, hrepr] at ht
    have hnL : 0 ≤ ∫ p, g (L p) ∂rankOneFiberMeasure ε t :=
      integral_nonneg (fun p => hgn (L p))
    have hn : 0 ≤ ∫ p, g p ∂rankOneFiberMeasure ε t := integral_nonneg hgn
    simpa only [ENNReal.toReal_ofReal hnL, ENNReal.toReal_ofReal hn] using
      congrArg ENNReal.toReal ht
  simp_rw [← CompactlySupportedContinuousMap.toReal_apply f]
  change (∫ p, g p ∂Measure.map L (rankOneFiberMeasure ε s)) = _
  rw [L.isClosedEmbedding.integral_map g]
  exact congrFun (Measure.eq_of_ae_eq hae' hcL hc) s

end Langlands.Shimura.KottwitzReal
