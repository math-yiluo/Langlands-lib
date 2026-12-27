import Langlands.Endoscopy.EllipticSL2.RealConeChart

/-! # The measure of the logarithmic chart on a Jordan quotient -/

noncomputable section
open scoped MatrixGroups NNReal ENNReal
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] orbitMeasurable
attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
set_option autoImplicit false

variable {x ε : ℝ} {hx : x ^ 2 = 1} (he : ε ^ 2 = 1)

private def upper (s : ℝ) : SL(2, ℝ) := ⟨!![1,s;0,1], by simp [Matrix.det_fin_two]⟩

private theorem upper_continuous : Continuous upper := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

include he in
private theorem ae_upper (q : orbitQuotient (jordan hx ε)) :
    ∀ᵐ s : ℝ, (orb (rightTranslate _ (upper s) q)).val 0 1 ≠ 0 := by
  have hε : ε ≠ 0 := by rintro rfl; norm_num at he
  induction q using Quotient.inductionOn with
  | h g =>
    let k := g⁻¹
    filter_upwards [volume.ae_ne (k.val 0 0 / k.val 1 0)] with s hs
    have hn : k.val 0 0 - s * k.val 1 0 ≠ 0 := by
      intro h
      by_cases hw : k.val 1 0 = 0
      · have hu : k.val 0 0 = 0 := by simpa [hw] using h
        have hd := k.property
        rw [Matrix.det_fin_two, hu, hw] at hd
        norm_num at hd
      · exact hs ((eq_div_iff hw).mpr (sub_eq_zero.mp h).symm)
    change ((g * upper s)⁻¹ * jordan hx ε * (g * upper s)).val 0 1 ≠ 0
    have h := conjugate (ε := ε) hx (g * upper s)⁻¹
    rw [inv_inv] at h
    have hk : ((g * upper s)⁻¹).val 0 0 = k.val 0 0 - s * k.val 1 0 := by
      rw [mul_inv_rev]
      change ((upper s)⁻¹ * k).val 0 0 = _
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [upper, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, sub_eq_add_neg]
    rw [h]
    exact mul_ne_zero hε (pow_ne_zero _ (hk ▸ hn : ((g * upper s)⁻¹).val 0 0 ≠ 0))

variable {ν : Measure (orbitQuotient (jordan hx ε))} [IsFiniteMeasureOnCompacts ν]
  (hν : ∀ g : SL(2, ℝ), MeasurePreserving (rightTranslate _ g) ν ν)

include he hν in
theorem ae_chart : ∀ᵐ q ∂ν, (orb q).val 0 1 ≠ 0 := by
  have : SigmaCompactSpace (orbitQuotient (jordan hx ε)) := by
    apply isSigmaCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (leftQuotient_isOpenQuotientMap
      (orbitCentralizer (jordan hx ε))).surjective]
    exact isSigmaCompact_range (leftQuotient_isOpenQuotientMap _).continuous
  let P := fun (q : orbitQuotient (jordan hx ε)) (s : ℝ) =>
    (orb (rightTranslate _ (upper s) q)).val 0 1 ≠ 0
  have hm : MeasurableSet {y : orbitQuotient (jordan hx ε) × ℝ | P y.1 y.2} := by
    have ho := orb_continuous hx ε
    have hu := upper_continuous
    simp only [P, orb_right]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h : ∀ᵐ s : ℝ, ∀ᵐ q ∂ν, P q s :=
    (Measure.ae_ae_comm (p := P) hm).mp (ae_of_all _ (ae_upper he))
  obtain ⟨s, hs⟩ := h.exists
  have ho := orb_continuous hx ε
  have hh := hν (upper s)
  rw [← hh.map_eq]
  exact (ae_map_iff hh.measurable.aemeasurable
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).mpr hs

include he hν in
private theorem chart_finite : IsFiniteMeasureOnCompacts (ν.map chart) where
  lt_top_of_isCompact := by
    intro K hK
    rw [map_apply (chart_measurable hx ε) hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono_ae ?_)
      ((hK.image (chartLift_continuous he hx)).measure_lt_top (μ := ν))
    filter_upwards [ae_chart he hν] with q hq hKq using ⟨chart q, hKq, chartLift_chart he hq⟩

include he hν in
private theorem chart_preserving (g : SL(2, ℝ)) (T : ℝ × ℝ → ℝ × ℝ) (hT : Measurable T)
    (h : ∀ q : orbitQuotient (jordan hx ε), (orb q).val 0 1 ≠ 0 →
      chart (rightTranslate _ g q) = T (chart q)) :
    MeasurePreserving T (ν.map chart) (ν.map chart) := by
  refine ⟨hT, ?_⟩
  have hm := chart_measurable hx ε
  rw [map_map hT hm]
  calc
    _ = ν.map (chart ∘ rightTranslate _ g) := by
      apply Measure.map_congr
      filter_upwards [ae_chart he hν] with q hq using (h q hq).symm
    _ = _ := by rw [← map_map hm (hν g).measurable, (hν g).map_eq]

include he hν in
theorem chart_haar [NeZero ν] : (ν.map chart).IsAddHaarMeasure := by
  have := chart_finite he hν
  have : NeZero (ν.map chart) := by
    constructor
    intro h
    have hu := congrArg (fun m : Measure (ℝ × ℝ) => m Set.univ) h
    simp [Measure.map_apply (chart_measurable hx ε)] at hu
    exact (NeZero.ne ν) hu
  apply haar_of_shear
  · intro s
    apply chart_preserving he hν (lowerUnipotent (ε * s)) _ (by unfold shear; fun_prop)
    exact fun _ hb => chart_shear he hb s
  · intro t
    apply chart_preserving he hν (RealPlane.shift t) _ (by fun_prop)
    exact fun _ hb => chart_shift he hb t

/-- The mass of a unit square in the Jordan quotient coordinates. -/
def quotientScale (ν : Measure (orbitQuotient (jordan hx ε))) : ℝ≥0 :=
  ((ν.map chart) ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1))).toNNReal

private theorem plane_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs (IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))

attribute [local instance] plane_haar
variable [NeZero ν]
include he hν

theorem map_chart : ν.map chart = quotientScale ν • volume := by
  have := chart_haar he hν
  have hm := isAddLeftInvariant_eq_smul (ν.map chart) (volume : Measure (ℝ × ℝ))
  unfold quotientScale
  rw [hm]
  have hbox : volume ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  rw [Measure.smul_apply, hbox]
  simp

theorem quotientScale_pos : 0 < quotientScale ν := by
  have := chart_haar he hν
  by_contra! h
  have hm := map_chart he hν
  rw [nonpos_iff_eq_zero.mp h, zero_smul] at hm
  exact NeZero.ne _ hm

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
