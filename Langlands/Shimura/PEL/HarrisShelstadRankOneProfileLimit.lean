import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The missing interval in the rank-one orbital profile -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

private def splitRadius (t x : ℝ) : ℝ := Real.sqrt (x ^ 2 + t ^ 2)

private def ellipticRadius (t x : ℝ) : ℝ := Real.sqrt (x ^ 2 - t ^ 2)

/-- The profile at discriminant `-t²`, truncated to `[-R,R]` in the axial coordinate. -/
def rankOneSplitProfile (R : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in Icc (-R) R, F (x, splitRadius t x)

/-- The profile at discriminant `t²`. Points of the axial interval `(-t,t)`
are absent from the real level set. -/
def rankOneEllipticProfile (R : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (Ioo (-t) t)ᶜ ∩ Icc (-R) R, F (x, ellipticRadius t x)

/-- The normalized difference of the two rank-one discriminant profiles
tends to minus the test value at the singular point. -/
def HarrisShelstadRankOneProfileLimitStatement : Prop :=
  ∀ (R : ℝ), 0 < R →
  ∀ (F : ℝ × ℝ → ℂ), Continuous F →
  ∀ (L : ℝ≥0), (∀ x, LipschitzWith L (fun r => F (x, r))) →
  Tendsto (fun t => (2 * t)⁻¹ • (rankOneEllipticProfile R F t - rankOneSplitProfile R F t))
    (𝓝[Set.Ioi 0] 0) (𝓝 (-F (0, 0)))

private theorem splitRadius_ge (t x : ℝ) : t ≤ splitRadius t x :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])

private theorem ellipticRadius_le (t x : ℝ) : ellipticRadius t x ≤ splitRadius t x :=
  Real.sqrt_le_sqrt (by linarith [sq_nonneg t])

private theorem radius_difference {t x : ℝ} (ht : 0 < t) (hx : t ≤ |x|) :
    (splitRadius t x - ellipticRadius t x) / (2 * t) =
      t / (splitRadius t x + ellipticRadius t x) := by
  have hsum : 0 < splitRadius t x + ellipticRadius t x :=
    ht.trans_le ((splitRadius_ge t x).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hsq : 0 ≤ x ^ 2 - t ^ 2 := by
    rw [← sq_abs x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ |x| + t by positivity)]
  have ha : splitRadius t x ^ 2 = x ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hb : ellipticRadius t x ^ 2 = x ^ 2 - t ^ 2 := Real.sq_sqrt hsq
  apply (div_eq_div_iff (by positivity) hsum.ne').mpr
  nlinarith

private theorem tendsto_missingInterval (R : ℝ) (hR : 0 < R) (F : ℝ × ℝ → ℂ)
    (hF : Continuous F) :
    Tendsto (fun t : ℝ => (2 * t)⁻¹ •
      ∫ x in Ioo (-t) t, F (x, splitRadius t x) ∂(volume.restrict (Icc (-R) R)))
      (𝓝[Set.Ioi 0] 0) (𝓝 (F (0, 0))) := by
  let g (t x : ℝ) := F (t * x, splitRadius t (t * x))
  have hjoint : Continuous (fun p : ℝ × ℝ => g p.1 p.2) := by
    unfold g splitRadius
    fun_prop
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).bddAbove_image hjoint.norm.continuousOn
  have hg (t : ℝ) : Continuous (g t) := hjoint.comp (continuous_const.prodMk continuous_id)
  have hlimit : Tendsto (fun t => ∫ x in (-1 : ℝ)..1, g t x)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ _ in (-1 : ℝ)..1, F (0, 0))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun t => (hg t).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with t ht ht₁
      refine ae_of_all _ fun x hx => hB ⟨(t, x), ⟨⟨ht.le, ht₁.le⟩, ?_⟩, rfl⟩
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using uIoc_subset_uIcc hx
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun x _ => ?_
      have h : Continuous (fun t => g t x) :=
        hjoint.comp (continuous_id.prodMk continuous_const)
      simpa [g, splitRadius] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  have hhalf := tendsto_const_nhds (x := (2 : ℝ)⁻¹) |>.smul hlimit
  have hval : (2 : ℝ)⁻¹ • (∫ _ in (-1 : ℝ)..1, F (0, 0)) = F (0, 0) := by
    rw [intervalIntegral.integral_const, ← mul_smul]
    norm_num
  rw [hval] at hhalf
  apply hhalf.congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with t ht htR
  have htpos : 0 < t := ht
  have hsub : Ioo (-t) t ⊆ Icc (-R) R := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.le.trans htR.le⟩
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (f := fun x => F (x, splitRadius t x)) (a := (-1 : ℝ)) (b := 1) t
  simp only [mul_neg, mul_one] at hscale
  change (2 : ℝ)⁻¹ • (∫ x in (-1 : ℝ)..1, g t x) = _
  rw [Measure.restrict_restrict_of_subset hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -t ≤ t), ← hscale, smul_smul]
  congr 1
  field_simp

set_option maxHeartbeats 1000000 in
theorem harrisShelstadRankOneProfileLimit : HarrisShelstadRankOneProfileLimitStatement := by
  intro R hR F hF L hL
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  let outside (t : ℝ) := (Ioo (-t) t)ᶜ
  let difference (t x : ℝ) :=
    (2 * t)⁻¹ • (F (x, ellipticRadius t x) - F (x, splitRadius t x))
  let tail (t : ℝ) := (outside t).indicator (difference t)
  have hbound (t x : ℝ) (ht : 0 < t) :
      ‖tail t x‖ ≤ (L : ℝ) * (t / (splitRadius t x + ellipticRadius t x)) := by
    have hsum : 0 < splitRadius t x + ellipticRadius t x :=
      ht.trans_le ((splitRadius_ge t x).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    by_cases hx : x ∈ outside t
    · have hx' : t ≤ |x| := by
        by_contra! h
        exact hx (abs_lt.mp h)
      have hLip := (hL x).norm_sub_le (ellipticRadius t x) (splitRadius t x)
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ellipticRadius_le t x)),
        neg_sub] at hLip
      change ‖(outside t).indicator (difference t) x‖ ≤ _
      rw [indicator_of_mem hx]
      dsimp only [difference]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (2 * t)⁻¹)]
      calc
        _ ≤ (2 * t)⁻¹ * ((L : ℝ) * (splitRadius t x - ellipticRadius t x)) :=
          mul_le_mul_of_nonneg_left hLip (by positivity)
        _ = _ := by rw [← radius_difference ht hx']; ring
    · change ‖(outside t).indicator (difference t) x‖ ≤ _
      rw [indicator_of_notMem hx, norm_zero]
      positivity
  have htail : Tendsto (fun t => ∫ x, tail t x ∂μ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (L : ℝ))
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous (difference t) := by
        unfold difference ellipticRadius splitRadius
        fun_prop
      exact (hc.stronglyMeasurable.indicator measurableSet_Ioo.compl).aestronglyMeasurable
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      refine ae_of_all μ fun x => (hbound t x ht).trans ?_
      have hge : t ≤ splitRadius t x + ellipticRadius t x :=
        (splitRadius_ge t x).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      exact mul_le_of_le_one_right L.coe_nonneg ((div_le_one (ht.trans_le hge)).mpr hge)
    · exact continuousOn_const.integrableOn_compact isCompact_Icc
    · refine ae_of_all μ fun x => ?_
      by_cases hx : x = 0
      · subst x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with t ht
        change (0 : ℂ) = (outside t).indicator (difference t) 0
        rw [indicator_of_notMem]
        exact not_not_intro ⟨by linarith [show 0 < t from ht], ht⟩
      · apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have hsum : Tendsto (fun t => splitRadius t x + ellipticRadius t x)
            (𝓝[Set.Ioi 0] 0) (𝓝 (|x| + |x|)) := by
          have h : Continuous (fun t => splitRadius t x + ellipticRadius t x) := by
            unfold splitRadius ellipticRadius
            fun_prop
          simpa [splitRadius, ellipticRadius, Real.sqrt_sq_eq_abs] using
            (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
        have hpos : 0 < |x| + |x| := add_pos (abs_pos.mpr hx) (abs_pos.mpr hx)
        have hratio : Tendsto (fun t => (L : ℝ) * (t / (splitRadius t x + ellipticRadius t x)))
            (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
          simpa only [Pi.div_apply, id_eq, zero_div, mul_zero] using tendsto_const_nhds.mul
            ((tendsto_id.mono_left nhdsWithin_le_nhds).div hsum hpos.ne')
        exact tendsto_const_nhds.squeeze' hratio (Eventually.of_forall fun _ => norm_nonneg _)
          (eventually_mem_nhdsWithin.mono fun t ht => hbound t x ht)
  have hmissing := tendsto_missingInterval R hR F hF
  have hlimit := htail.sub hmissing
  rw [zero_sub] at hlimit
  refine hlimit.congr (fun t => ?_)
  let g (x : ℝ) := F (x, splitRadius t x)
  let e (x : ℝ) := F (x, ellipticRadius t x)
  have hg : Continuous g := by unfold g splitRadius; fun_prop
  have he : Continuous e := by unfold e ellipticRadius; fun_prop
  have hgi : Integrable g μ := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hei : Integrable e μ := he.continuousOn.integrableOn_compact isCompact_Icc
  have hpartition := integral_add_compl measurableSet_Ioo hgi (s := Ioo (-t) t)
  have htailEq : ∫ x, tail t x ∂μ = (2 * t)⁻¹ •
      ((∫ x in outside t, e x ∂μ) - ∫ x in outside t, g x ∂μ) := by
    change (∫ x, (outside t).indicator (fun x => (2 * t)⁻¹ • (e x - g x)) x ∂μ) = _
    rw [integral_indicator measurableSet_Ioo.compl, integral_smul,
      integral_sub hei.integrableOn hgi.integrableOn]
  change (∫ x, tail t x ∂μ) - (2 * t)⁻¹ • (∫ x in Ioo (-t) t, g x ∂μ) =
    (2 * t)⁻¹ • (rankOneEllipticProfile R F t - ∫ x, g x ∂μ)
  have hell : rankOneEllipticProfile R F t = ∫ x in outside t, e x ∂μ := by
    unfold rankOneEllipticProfile μ outside e
    rw [Measure.restrict_restrict measurableSet_Ioo.compl]
  rw [htailEq, hell, ← hpartition]
  simp only [outside, smul_sub, smul_add]
  abel

/-- When the split profiles vanish near the collision, the elliptic
profile divided by the root gap has the same limit. -/
theorem harrisShelstadRankOneProfileLimit_of_split_vanishing {R : ℝ} (hR : 0 < R)
    {F : ℝ × ℝ → ℂ} (hF : Continuous F) {L : ℝ≥0}
    (hL : ∀ x, LipschitzWith L (fun r => F (x, r)))
    (hvan : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, rankOneSplitProfile R F t = 0) :
    Tendsto (fun t => (2 * t)⁻¹ • rankOneEllipticProfile R F t)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-F (0, 0))) := by
  apply (harrisShelstadRankOneProfileLimit R hR F hF L hL).congr'
  filter_upwards [hvan] with t ht
  rw [ht, sub_zero]

/-- Uniformly in the root gap, the normalized profile difference is bounded by twice the axial
radius times the radial Lipschitz constant, plus a bound for the test. -/
theorem norm_rankOneProfileDifference_le {R : ℝ} (hR : 0 ≤ R) {F : ℝ × ℝ → ℂ}
    (hF : Continuous F) {L : ℝ≥0} (hL : ∀ x, LipschitzWith L (fun r => F (x, r)))
    {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖(2 * t)⁻¹ • (rankOneEllipticProfile R F t - rankOneSplitProfile R F t)‖ ≤
      2 * R * L + M := by
  set μ : Measure ℝ := volume.restrict (Icc (-R) R) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let g (x : ℝ) := F (x, splitRadius t x)
  let e (x : ℝ) := F (x, ellipticRadius t x)
  have hg : Continuous g := by unfold g splitRadius; fun_prop
  have he : Continuous e := by unfold e ellipticRadius; fun_prop
  have hgi : Integrable g μ := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hei : Integrable e μ := he.continuousOn.integrableOn_compact isCompact_Icc
  have hpartition := integral_add_compl measurableSet_Ioo hgi (s := Ioo (-t) t)
  have hell : rankOneEllipticProfile R F t = ∫ x in (Ioo (-t) t)ᶜ, e x ∂μ := by
    unfold rankOneEllipticProfile e
    rw [hμ, Measure.restrict_restrict measurableSet_Ioo.compl]
  have hdecomp : rankOneEllipticProfile R F t - rankOneSplitProfile R F t =
      (∫ x, (Ioo (-t) t)ᶜ.indicator (fun x => e x - g x) x ∂μ) -
        ∫ x in Ioo (-t) t, g x ∂μ := by
    rw [integral_indicator measurableSet_Ioo.compl,
      integral_sub hei.integrableOn hgi.integrableOn, hell]
    change _ - ∫ x, g x ∂μ = _
    rw [← hpartition]
    abel
  have hgap (x : ℝ) (hx : x ∈ (Ioo (-t) t)ᶜ) : ‖e x - g x‖ ≤ 2 * t * L := by
    have hx' : t ≤ |x| := by
      by_contra! h
      exact hx (abs_lt.mp h)
    have hsum : t ≤ splitRadius t x + ellipticRadius t x :=
      (splitRadius_ge t x).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hdiff : splitRadius t x - ellipticRadius t x ≤ 2 * t := by
      have h1 : t / (splitRadius t x + ellipticRadius t x) ≤ 1 :=
        div_le_one_of_le₀ hsum (ht.le.trans hsum)
      rw [← radius_difference ht hx', div_le_one (by positivity)] at h1
      exact h1
    have hLip := (hL x).norm_sub_le (ellipticRadius t x) (splitRadius t x)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (ellipticRadius_le t x)),
      neg_sub] at hLip
    calc ‖e x - g x‖ ≤ L * (splitRadius t x - ellipticRadius t x) := hLip
      _ ≤ L * (2 * t) := mul_le_mul_of_nonneg_left hdiff L.coe_nonneg
      _ = 2 * t * L := by ring
  have hout : ‖∫ x, (Ioo (-t) t)ᶜ.indicator (fun x => e x - g x) x ∂μ‖ ≤
      2 * t * L * (2 * R) := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 2 * t * L)
      (f := (Ioo (-t) t)ᶜ.indicator (fun x => e x - g x)) (Eventually.of_forall fun x => by
        by_cases hx : x ∈ (Ioo (-t) t)ᶜ
        · rw [indicator_of_mem hx]
          exact hgap x hx
        · rw [indicator_of_notMem hx, norm_zero]
          positivity)
    rwa [hμ, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith),
      sub_neg_eq_add, ← two_mul] at h
  have hin : ‖∫ x in Ioo (-t) t, g x ∂μ‖ ≤ M * (2 * t) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Ioo (-t) t) (f := g)
      (C := M) (measure_lt_top μ _) (fun x _ => hM _)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM 0)))
    rw [hμ, measureReal_restrict_apply measurableSet_Ioo]
    calc volume.real (Ioo (-t) t ∩ Icc (-R) R) ≤ volume.real (Ioo (-t) t) :=
          measureReal_mono inter_subset_left measure_Ioo_lt_top.ne
      _ = 2 * t := by
          rw [Real.volume_real_Ioo_of_le (by linarith)]
          ring
  rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * t)⁻¹)]
  calc (2 * t)⁻¹ * ‖(∫ x, (Ioo (-t) t)ᶜ.indicator (fun x => e x - g x) x ∂μ) -
        ∫ x in Ioo (-t) t, g x ∂μ‖ ≤
        (2 * t)⁻¹ * (2 * t * L * (2 * R) + M * (2 * t)) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hout hin))
          (by positivity)
    _ = 2 * R * L + M := by
        field_simp

end Langlands.Shimura.KottwitzReal
