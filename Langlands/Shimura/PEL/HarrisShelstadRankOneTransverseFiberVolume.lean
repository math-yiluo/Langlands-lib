import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialBoxAverage
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! Fiber volumes in the transverse exponential coordinates of the rank-one model. -/

noncomputable section

open Filter MeasureTheory Metric Set Langlands.LinearLieGroup
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "T" => Fin 2 → ℝ

private theorem rankOneFiberPoint_polarCoord_of_re_pos {ε s : ℝ} (hε : ε ^ 2 = 1)
    {p : V} (hs : rankOneQuadraticForm ε p = s) (hp : 0 < p.2.re) :
    rankOneFiberPolarCoord p ∈ rankOneFiberPolarDomain ε s ∧
      rankOneFiberPoint ε s (rankOneFiberPolarCoord p) = p := by
  have hrad : ε * (s - p.1 ^ 2) = ‖p.2‖ ^ 2 := by
    rw [← hs, rankOneQuadraticForm, Complex.normSq_eq_norm_sq]
    linear_combination (‖p.2‖ ^ 2) * hε
  have hp0 : p.2 ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hD : rankOneFiberPolarCoord p ∈ rankOneFiberPolarDomain ε s := by
    refine ⟨?_, Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr (Or.inl hp.le)⟩
    change 0 < ε * (s - p.1 ^ 2)
    rw [hrad]
    exact pow_pos (norm_pos_iff.mpr hp0) _
  refine ⟨hD, ?_⟩
  have he := (rankOneFiberPoint_image hε (singleton_subset_iff.mpr hD))
  have hm : p ∈ rankOneFiberPoint ε s '' {rankOneFiberPolarCoord p} := by
    rw [he]
    exact ⟨⟨hs, Or.inl hp⟩, rfl⟩
  rcases hm with ⟨q, hq, heq⟩
  rwa [mem_singleton_iff.mp hq] at heq

/-- The polar mass of a small transverse exponential box, normalized by its coordinate area,
converges to `2 * ρ`. The orbit map is injective on some such box. -/
def HarrisShelstadRankOneTransverseFiberVolumeStatement : Prop :=
  ∀ (r : ℕ) (x ρ : ℝ) (hρ : 0 < ρ),
    let P := rankOneTransverseOrbit r x ρ hρ.ne'
    let ε := rankOneSignatureSign r
    let s := rankOneQuadraticForm ε (x, (ρ : ℂ))
    (∃ δ > 0, InjOn P (ball 0 δ)) ∧
      Tendsto (fun a : ℝ => (rankOneFiberMeasure ε s).real (P '' ball 0 a) / (2 * a) ^ 2)
        (𝓝[>] 0) (𝓝 (2 * ρ))

theorem harrisShelstadRankOneTransverseFiberVolume :
    HarrisShelstadRankOneTransverseFiberVolumeStatement := by
  intro r x ρ hρ
  let P := rankOneTransverseOrbit r x ρ hρ.ne'
  let F := rankOneTransversePolar r x ρ hρ.ne'
  let ε := rankOneSignatureSign r
  let s := rankOneQuadraticForm ε (x, (ρ : ℂ))
  let J := rankOnePolarJacobian r ρ
  let e : T ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he (t : T) : e (F t) = rankOneFiberPolarCoord (P t) :=
    (LinearEquiv.finTwoArrow ℝ ℝ).apply_symm_apply _
  obtain ⟨hF, hJ⟩ := harrisShelstadRankOneOrbitJacobian r x ρ hρ
  have hu : IsUnit J := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
    intro h
    change J.det = 0 at h
    change |J.det| = 4 * ρ at hJ
    rw [h, abs_zero] at hJ
    linarith
  let J' := ContinuousLinearEquiv.unitsEquiv ℝ T hu.unit
  have hF' : HasFDerivAt F (J' : T →L[ℝ] T) 0 := hF
  have hdiff := contDiffAt_rankOneTransversePolar r x ρ hρ
  let chart := hdiff.toOpenPartialHomeomorph F hF' (by simp)
  have hchart : (chart : T → T) = F := hdiff.toOpenPartialHomeomorph_coe hF' _
  have h0chart : (0 : T) ∈ chart.source := hdiff.mem_toOpenPartialHomeomorph_source hF' _
  obtain ⟨W, hW, hW'⟩ := hdiff.contDiffOn (m := 1) (by simp) (by simp)
  have hpos : {t : T | 0 < (P t).2.re} ∈ 𝓝 0 := by
    have hc : Continuous (fun t => (P t).2.re) :=
      Complex.continuous_re.comp (contDiff_rankOneTransverseOrbit r x ρ hρ.ne').continuous.snd
    exact hc.continuousAt.eventually (lt_mem_nhds (show 0 < (P 0).2.re by simpa [P] using hρ))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart.open_source.mem_nhds h0chart) (inter_mem hW hpos))
  have hsub : ball (0 : T) δ ⊆ chart.source := fun _ ht => (hball ht).1
  have hbox : ContDiffOn ℝ 1 F (ball (0 : T) δ) := hW'.mono fun _ ht => (hball ht).2.1
  change (∃ d > 0, InjOn P (ball 0 d)) ∧ _
  constructor
  · refine ⟨δ, hδ, fun t ht u hu' h => ?_⟩
    apply chart.injOn (hsub ht) (hsub hu')
    rw [hchart, ← e.injective.eq_iff, he, he, h]
  · let density : T → ℝ := fun t => (2 : ℝ)⁻¹ * |(fderiv ℝ F t).det|
    have hdensity : ContinuousOn density (ball (0 : T) δ) :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hbox.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).abs).const_mul _
    have hz : density 0 = 2 * ρ := by
      change (2 : ℝ)⁻¹ * |(fderiv ℝ F 0).det| = _
      rw [hF.fderiv, hJ]
      ring
    rw [← hz]
    refine (tendsto_average_ball_zero_fin 2 hδ hdensity).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with a ha
    let B := ball (0 : T) a
    let S := F '' B
    let S' := e '' S
    have hB : B ⊆ ball (0 : T) δ := ball_subset_ball ha.2.le
    have hS : IsOpen S := by
      change IsOpen (F '' B)
      rw [← hchart]
      exact chart.isOpen_image_of_subset_source isOpen_ball (hB.trans hsub)
    have hcoord (t : T) (ht : t ∈ B) := rankOneFiberPoint_polarCoord_of_re_pos
      (rankOneSignatureSign_sq r) (rankOneQuadraticForm_adjointEquiv _ _) (hball (hB ht)).2.2
    have hS' : S' ⊆ rankOneFiberPolarDomain ε s := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [he]
      exact (hcoord t ht).1
    have horbit : P '' B = rankOneFiberPoint ε s '' S' := by
      change P '' B = rankOneFiberPoint ε s '' (e '' (F '' B))
      rw [← image_comp, ← image_comp]
      apply EqOn.image_eq
      intro t ht
      rw [Function.comp_apply, Function.comp_apply, he]
      exact (hcoord t ht).2.symm
    have hmeasure : volume.real S' = volume.real S := by
      rw [show S' = e.symm ⁻¹' S from e.image_eq_preimage_symm _, measureReal_def,
        (volume_preserving_finTwoArrow ℝ).symm.measure_preimage_equiv S, measureReal_def]
    have hchange : volume.real S = ∫ t in B, |(fderiv ℝ F t).det| := by
      have hinj : InjOn F B := by
        rw [← hchart]
        exact chart.injOn.mono (hB.trans hsub)
      have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        (fun t ht => ((hbox.differentiableOn (by simp) t (hB ht)).differentiableAt
          (isOpen_ball.mem_nhds (hB ht))).hasFDerivAt.hasFDerivWithinAt) hinj (fun _ => (1 : ℝ))
      simpa [S, smul_eq_mul] using hcv
    have harea : (rankOneFiberMeasure ε s).real (P '' B) = ∫ t in B, density t := by
      rw [horbit, measureReal_rankOneFiberPoint_image (rankOneSignatureSign_sq r)
        (e.measurableEmbedding.measurableSet_image' hS.measurableSet) hS', hmeasure, hchange]
      exact (integral_const_mul _ _).symm
    change (∫ t in B, density t) / (2 * a) ^ 2 =
      (rankOneFiberMeasure ε s).real (P '' B) / (2 * a) ^ 2
    rw [harea]

end Langlands.Shimura.KottwitzReal
