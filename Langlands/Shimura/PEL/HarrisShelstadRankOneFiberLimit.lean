import Langlands.Shimura.PEL.HarrisShelstadRankOneFiberInvariance
import Langlands.Shimura.PEL.HarrisShelstadRankOneProfileLimit
import Mathlib.MeasureTheory.Integral.Prod

/-! # The rank-one limit in the discriminant fiber measures -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Θ" => Ioo (-π) π

private def polarTest (f : V → ℂ) (p : ℝ × ℝ) (θ : ℝ) : ℂ :=
  f (p.1, Complex.polarCoord.symm (p.2, θ))

private def angleIntegral (f : V → ℂ) (p : ℝ × ℝ) : ℂ := ∫ θ in Θ, polarTest f p θ

private theorem continuous_polarTest {f : V → ℂ} (hf : Continuous f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => polarTest f p.1 p.2) := by
  simp only [polarTest, Complex.polarCoord_symm_apply]
  fun_prop

private theorem polarMap_dist (p q : ℝ × ℝ) (θ : ℝ) :
    dist (p.1, Complex.polarCoord.symm (p.2, θ)) (q.1, Complex.polarCoord.symm (q.2, θ)) =
      dist p q := by
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Complex.polarCoord_symm_apply]
  rw [← sub_mul, norm_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.norm_cos_add_sin_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real]

private theorem angleIntegrable {f : V → ℂ} (hf : Continuous f) (p : ℝ × ℝ) :
    IntegrableOn (polarTest f p) Θ volume := by
  have h : Continuous (polarTest f p) :=
    (continuous_polarTest hf).comp (continuous_const.prodMk continuous_id)
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem angleMeasure : (volume : Measure ℝ).real Θ = 2 * π := by
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  ring

private theorem lipschitzWith_angleIntegral {f : V → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith (L * Real.toNNReal (2 * π)) (angleIntegral f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [dist_eq_norm, angleIntegral, angleIntegral, ← integral_sub
    (angleIntegrable hf.continuous p) (angleIntegrable hf.continuous q)]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict Θ) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Ioo_subset_Icc_self : Θ ⊆ Icc (-π) π)).trans_lt
      isCompact_Icc.measure_lt_top
  apply (norm_integral_le_of_norm_le_const (C := (L : ℝ) * dist p q) ?_).trans_eq
  · rw [measureReal_restrict_apply_univ, angleMeasure, NNReal.coe_mul,
      Real.coe_toNNReal _ (by positivity)]
    ring
  · exact Eventually.of_forall fun θ => by
      simpa only [polarTest, ← dist_eq_norm, polarMap_dist] using hf.dist_le_mul
        (p.1, Complex.polarCoord.symm (p.2, θ)) (q.1, Complex.polarCoord.symm (q.2, θ))

private theorem angleIntegral_zero (f : V → ℂ) : angleIntegral f (0, 0) = (2 * π) • f (0, 0) := by
  simp only [angleIntegral, polarTest, Complex.polarCoord_symm_apply, Complex.ofReal_zero,
    zero_mul]
  rw [integral_const, measureReal_restrict_apply_univ, angleMeasure]

private theorem integral_fiber_eq_axial {f : V → ℂ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ p : V, p.1 ∉ Icc (-R) R → f p = 0) (ε s : ℝ) :
    (∫ p, f p ∂rankOneFiberMeasure ε s) = (2 : ℝ)⁻¹ •
      ∫ x in {x : ℝ | 0 < ε * (s - x ^ 2)} ∩ Icc (-R) R,
        angleIntegral f (x, Real.sqrt (ε * (s - x ^ 2))) := by
  let S : Set ℝ := {x : ℝ | 0 < ε * (s - x ^ 2)}
  let P := rankOneFiberPoint ε s
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hP : Continuous P := (continuous_rankOneFiberPoint ε).comp (continuous_const.prodMk continuous_id)
  have hi : IntegrableOn (f ∘ P) ((S ∩ Icc (-R) R) ×ˢ Θ) volume :=
    ((hf.comp hP).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono inter_subset_right Ioo_subset_Icc_self)
  have htrim : (∫ p in S ×ˢ Θ, f (P p)) = ∫ p in (S ∩ Icc (-R) R) ×ˢ Θ, f (P p) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hS.prod measurableSet_Ioo)
      (prod_mono inter_subset_left Subset.rfl)
    intro p hp
    exact hR (P p) (fun hx => hp.2 ⟨⟨hp.1.1, hx⟩, hp.1.2⟩)
  rw [rankOneFiberMeasure, integral_smul_measure,
    integral_map hP.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  change (2 : ℝ≥0∞)⁻¹.toReal • (∫ p in S ×ˢ Θ, f (P p)) = _
  rw [htrim]
  change Integrable (f ∘ P) (((volume : Measure ℝ).prod volume).restrict
    ((S ∩ Icc (-R) R) ×ˢ Θ)) at hi
  rw [← Measure.prod_restrict] at hi
  change (2 : ℝ≥0∞)⁻¹.toReal • (∫ p, (f ∘ P) p ∂((volume : Measure ℝ).prod volume).restrict
    ((S ∩ Icc (-R) R) ×ˢ Θ)) = _
  rw [← Measure.prod_restrict, integral_prod _ hi, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rfl

private theorem fiber_eq_split {f : V → ℂ} {R t : ℝ} (hf : Continuous f)
    (hR : ∀ p : V, p.1 ∉ Icc (-R) R → f p = 0) (ht : 0 < t) :
    (∫ p, f p ∂rankOneFiberMeasure (-1) (-(t ^ 2))) =
      (2 : ℝ)⁻¹ • rankOneSplitProfile R (angleIntegral f) t := by
  rw [integral_fiber_eq_axial hf hR]
  have he (x : ℝ) : (-1 : ℝ) * (-(t ^ 2) - x ^ 2) = x ^ 2 + t ^ 2 := by ring
  have hpos (x : ℝ) : 0 < x ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ht)
  simp only [he, hpos, ofPred_true, univ_inter]
  rfl

private theorem fiber_eq_elliptic {f : V → ℂ} {R t : ℝ} (hf : Continuous f)
    (hR : ∀ p : V, p.1 ∉ Icc (-R) R → f p = 0) (ht : 0 < t) :
    (∫ p, f p ∂rankOneFiberMeasure (-1) (t ^ 2)) =
      (2 : ℝ)⁻¹ • rankOneEllipticProfile R (angleIntegral f) t := by
  rw [integral_fiber_eq_axial hf hR]
  have he (x : ℝ) : (-1 : ℝ) * (t ^ 2 - x ^ 2) = x ^ 2 - t ^ 2 := by ring
  simp only [he]
  unfold rankOneEllipticProfile
  have hset : ({x : ℝ | 0 < x ^ 2 - t ^ 2} ∩ Icc (-R) R) =ᵐ[(volume : Measure ℝ)]
      (Ioo (-t) t)ᶜ ∩ Icc (-R) R := by
    filter_upwards [(volume : Measure ℝ).ae_ne t, (volume : Measure ℝ).ae_ne (-t)] with x hp hn
    apply propext
    change (0 < x ^ 2 - t ^ 2 ∧ x ∈ Icc (-R) R) ↔
      (x ∉ Ioo (-t) t ∧ x ∈ Icc (-R) R)
    rw [sub_pos, ← sq_abs x, sq_lt_sq₀ ht.le (abs_nonneg x)]
    refine and_congr_left' ⟨?_, ?_⟩
    · exact fun h hx => h.not_ge (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    · intro hx
      by_contra! h
      obtain ⟨hl, hr⟩ := abs_le.mp h
      exact hx ⟨lt_of_le_of_ne hl (Ne.symm hn), lt_of_le_of_ne hr hp⟩
  rw [setIntegral_congr_set hset]
  rfl

/-- The area of the definite level in the Lebesgue disintegration. -/
theorem rankOneFiberMeasure_definite_univ {t : ℝ} (ht : 0 < t) :
    rankOneFiberMeasure 1 (t ^ 2) univ = ENNReal.ofReal (2 * π * t) := by
  have hd : {x : ℝ | 0 < (1 : ℝ) * (t ^ 2 - x ^ 2)} = Ioo (-t) t := by
    ext x
    rw [mem_ofPred_eq, one_mul, sub_pos, ← sq_abs x, sq_lt_sq₀ (abs_nonneg x) ht.le, abs_lt]
    rfl
  have hP : Continuous (rankOneFiberPoint 1 (t ^ 2)) :=
    (continuous_rankOneFiberPoint 1).comp (continuous_const.prodMk continuous_id)
  rw [rankOneFiberMeasure, hd, Measure.smul_apply, Measure.map_apply hP.measurable
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  change (2 : ℝ≥0∞)⁻¹ * ((volume : Measure ℝ).prod volume) (Ioo (-t) t ×ˢ Θ) = _
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith),
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem tendsto_definite {f : V → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    Tendsto (fun t : ℝ => (2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (f (0, 0))) := by
  have hdist (t : ℝ) (ht : 0 < t) :
      dist ((2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2))) (f (0, 0)) ≤ L * t := by
    let μ := rankOneFiberMeasure 1 (t ^ 2)
    have hmass := rankOneFiberMeasure_definite_univ ht
    have hreal : μ.real univ = 2 * π * t := by
      rw [measureReal_def, hmass, ENNReal.toReal_ofReal (by positivity)]
    have : IsFiniteMeasure μ := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
    have hnorm : ∀ᵐ p ∂μ, ‖p‖ ≤ t := by
      filter_upwards [rankOneQuadraticForm_ae_eq 1 (t ^ 2) (by norm_num)] with p hp
      simp only [rankOneQuadraticForm, one_mul, Complex.normSq_eq_norm_sq, ← sq_abs p.1] at hp
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      exact ⟨(sq_le_sq₀ (abs_nonneg _) ht.le).mp (by nlinarith [sq_nonneg ‖p.2‖]),
        (sq_le_sq₀ (norm_nonneg _) ht.le).mp (by nlinarith [sq_nonneg |p.1|])⟩
    have hbd : ∀ᵐ p ∂μ, ‖f p - f (0, 0)‖ ≤ L * t := by
      filter_upwards [hnorm] with p hp
      rw [← dist_eq_norm]
      exact (hf.dist_le_mul p (0, 0)).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Prod.mk_zero_zero, dist_zero_right] using hp) L.coe_nonneg)
    have hi : Integrable (fun p => f p - f (0, 0)) μ :=
      Integrable.of_bound (hf.continuous.sub continuous_const).aestronglyMeasurable _ hbd
    have hif : Integrable f μ := by
      exact (hi.add (integrable_const (f (0, 0)))).congr
        (Eventually.of_forall fun p => sub_add_cancel (f p) (f (0, 0)))
    have hscale : (2 * π * t)⁻¹ • (μ.real univ • f (0, 0)) = f (0, 0) := by
      rw [hreal, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    change dist ((2 * π * t)⁻¹ • ∫ p, f p ∂μ) (f (0, 0)) ≤ _
    rw [dist_eq_norm, ← hscale, ← smul_sub, (integral_const (μ := μ) (f (0, 0))).symm,
      ← integral_sub hif (integrable_const _), norm_smul, Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const hbd) (by positivity)).trans_eq
    rw [hreal, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  have htend : Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (L : ℝ) * t) := by fun_prop
    simpa only [mul_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ htend
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact hdist t ht

/-- The definite limit and the elliptic-minus-split limit have opposite signs at the origin. -/
def HarrisShelstadRankOneFiberLimitStatement : Prop :=
  ∀ (f : V → ℂ) (L : ℝ≥0), LipschitzWith L f → HasCompactSupport f →
    Tendsto (fun t : ℝ => (2 * π * t)⁻¹ • ((∫ p, f p ∂rankOneFiberMeasure (-1) (t ^ 2)) -
      ∫ p, f p ∂rankOneFiberMeasure (-1) (-(t ^ 2))))
      (𝓝[Set.Ioi 0] 0) (𝓝 (-f (0, 0))) ∧
    Tendsto (fun t : ℝ => (2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (f (0, 0)))

theorem harrisShelstadRankOneFiberLimit : HarrisShelstadRankOneFiberLimitStatement := by
  intro f L hf hfc
  refine ⟨?_, tendsto_definite hf⟩
  obtain ⟨K, hK, hfK⟩ := exists_compact_iff_hasCompactSupport.mpr hfc
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_fst.norm.continuousOn
  let R := max B 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have htrim (p : V) (hp : p.1 ∉ Icc (-R) R) : f p = 0 := by
    apply hfK
    intro hpK
    apply hp
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (hB ⟨p, hpK, rfl⟩).trans (le_max_left B 1))
  have hF := lipschitzWith_angleIntegral hf
  have hp := harrisShelstadRankOneProfileLimit R hR (angleIntegral f) hF.continuous
    (L * Real.toNNReal (2 * π))
    (fun x => LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Prod.dist_eq] using hF.dist_le_mul (x, a) (x, b))
  have hh := tendsto_const_nhds (x := ((2 * π)⁻¹ : ℝ)) |>.smul hp
  have hπ : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  rw [angleIntegral_zero, smul_neg, smul_smul, inv_mul_cancel₀ hπ.ne', one_smul] at hh
  apply hh.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [fiber_eq_elliptic hf.continuous htrim ht', fiber_eq_split hf.continuous htrim ht',
    ← smul_sub, smul_smul, smul_smul]
  congr 1
  field_simp [hπ.ne', ht'.ne']

/-- Vanishing on the split levels leaves the signed elliptic limit. -/
theorem harrisShelstadRankOneFiberLimit_of_split_vanishing {f : V → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hfc : HasCompactSupport f)
    (hvan : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, (∫ p, f p ∂rankOneFiberMeasure (-1) (-(t ^ 2))) = 0) :
    Tendsto (fun t : ℝ => (2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure (-1) (t ^ 2)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (-f (0, 0))) := by
  apply (harrisShelstadRankOneFiberLimit f L hf hfc).1.congr'
  filter_upwards [hvan] with t ht
  rw [ht, sub_zero]

/-- A bound for the normalized elliptic-minus-split fiber difference that is uniform in `t`. -/
theorem norm_rankOneFiberDifference_le {f : V → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ p : V, p.1 ∉ Icc (-R) R → f p = 0) {M : ℝ}
    (hM : ∀ p, ‖f p‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖(2 * π * t)⁻¹ • ((∫ p, f p ∂rankOneFiberMeasure (-1) (t ^ 2)) -
      ∫ p, f p ∂rankOneFiberMeasure (-1) (-(t ^ 2)))‖ ≤ 2 * R * L + M := by
  have hF := lipschitzWith_angleIntegral hf
  have hFM (p : ℝ × ℝ) : ‖angleIntegral f p‖ ≤ 2 * π * M := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Θ) (f := polarTest f p)
      (C := M) measure_Ioo_lt_top (fun θ _ => hM _)
    rw [angleMeasure] at h
    calc ‖angleIntegral f p‖ ≤ M * (2 * π) := h
      _ = 2 * π * M := by ring
  have hp := norm_rankOneProfileDifference_le hR0 hF.continuous
    (L := L * Real.toNNReal (2 * π))
    (fun x => LipschitzWith.of_dist_le_mul fun a b => by
      simpa [Prod.dist_eq] using hF.dist_le_mul (x, a) (x, b)) hFM ht
  have hπ : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hscalar : (2 * π * t)⁻¹ * (2 : ℝ)⁻¹ = (2 * π)⁻¹ * (2 * t)⁻¹ := by ring
  rw [fiber_eq_elliptic hf.continuous hR ht, fiber_eq_split hf.continuous hR ht, ← smul_sub,
    smul_smul, hscalar, ← smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖(2 * t)⁻¹ • (rankOneEllipticProfile R (angleIntegral f) t -
        rankOneSplitProfile R (angleIntegral f) t)‖ ≤
        (2 * π)⁻¹ * (2 * R * ↑(L * Real.toNNReal (2 * π)) + 2 * π * M) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 2 * R * L + M := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hπ.le]
        field_simp

/-- The normalized definite fiber integral is bounded by a bound for the test. -/
theorem norm_rankOneFiberDefinite_le {f : V → ℂ} {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M) {t : ℝ}
    (ht : 0 < t) :
    ‖(2 * π * t)⁻¹ • (∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2))‖ ≤ M := by
  have hmass := rankOneFiberMeasure_definite_univ ht
  have hreal : (rankOneFiberMeasure 1 (t ^ 2)).real univ = 2 * π * t := by
    rw [measureReal_def, hmass, ENNReal.toReal_ofReal (by positivity)]
  have : IsFiniteMeasure (rankOneFiberMeasure 1 (t ^ 2)) :=
    ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have h := norm_integral_le_of_norm_le_const (μ := rankOneFiberMeasure 1 (t ^ 2))
    (Eventually.of_forall hM)
  rw [hreal] at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 * π * t)⁻¹ * ‖∫ p, f p ∂rankOneFiberMeasure 1 (t ^ 2)‖ ≤
        (2 * π * t)⁻¹ * (M * (2 * π * t)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by
        field_simp

end Langlands.Shimura.KottwitzReal
