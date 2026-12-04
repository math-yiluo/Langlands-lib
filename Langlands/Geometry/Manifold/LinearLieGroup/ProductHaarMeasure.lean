import Langlands.Geometry.Manifold.LinearLieGroup.HaarDensity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Haar measure of open sets in second-kind exponential coordinates -/

noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Manifold ContDiff Topology ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

private theorem productCoordinates_image_eq {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤)
    {r : ℝ} {c : G → Fin d → ℝ} {W : Set G}
    (hleft : ∀ z ∈ ball 0 r, h.prodExp (⇑b) z ∈ W ∧ c (h.prodExp (⇑b) z) = z)
    (hright : ∀ y ∈ W, h.prodExp (⇑b) (c y) = y)
    {S : Set (Fin d → ℝ)} (hS : S ⊆ ball 0 r) :
    h.prodExp (⇑b) '' S = W ∩ c ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hW, hc⟩ := hleft z (hS hz)
    exact ⟨hW, show c (h.prodExp (⇑b) z) ∈ S by rwa [hc]⟩
  · rintro ⟨hy, hcy⟩
    exact ⟨c y, hcy, hright y hy⟩

/-- In a sufficiently small cube, Haar measure of the image of an open set
is the integral of a smooth positive density in second-kind coordinates. -/
theorem IsExpLieAlgebra.exists_prodExp_measure_real {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔤) :
    ∃ (r : ℝ) (ρ : (Fin d → ℝ) → ℝ),
      0 < r ∧ ContDiff ℝ ∞ ρ ∧ (∀ z ∈ ball 0 r, 0 < ρ z) ∧
      ∀ S : Set (Fin d → ℝ), IsOpen S → S ⊆ ball 0 r →
        IsOpen (h.prodExp (⇑b) '' S) ∧ μ.real (h.prodExp (⇑b) '' S) = ∫ z in S, ρ z := by
  letI : LocallyCompactSpace G := h.locallyCompactSpace
  letI : SecondCountableTopology G := secondCountableTopology_subgroup G
  letI : ChartedSpace 𝔤 G := h.chartedSpace
  letI := h.isManifold (n := (∞ : WithTop ℕ∞))
  obtain ⟨r, ρ, c, W, hr, hρ, hρpos, hW, hleft, hright, hc, hint⟩ :=
    h.exists_haar_density_prodExp μ b
  let P := h.prodExp (⇑b)
  let V := ball (0 : Fin d → ℝ) r
  have hP : Continuous P := h.continuous_prodExp _
  have hcW : ContinuousOn c W := by
    intro y hy
    have hc' : ContMDiffAt 𝓘(ℝ, 𝔤) 𝓘(ℝ, Fin d → ℝ) ∞ c y := by
      rw [h.contMDiffAt_iff_expG]
      exact hc y hy
    exact hc'.continuousAt.continuousWithinAt
  have himage_open {S : Set (Fin d → ℝ)} (hS : IsOpen S) (hSV : S ⊆ V) : IsOpen (P '' S) := by
    rw [productCoordinates_image_eq h b hleft hright hSV]
    exact hcW.isOpen_inter_preimage hW hS
  let K := P '' closedBall (0 : Fin d → ℝ) (r / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).image hP
  have hKV : K ⊆ P '' V :=
    image_mono (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨χ, hχone, hχcomp, hχsupp, hχnn⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK (himage_open isOpen_ball Subset.rfl) hKV
  let η : (Fin d → ℝ) → ℝ := fun z => χ (P z) * ρ z
  have hη : Continuous η := (χ.continuous.comp hP).mul hρ.continuous
  have hηnn : ∀ z ∈ V, 0 ≤ η z := fun z hz => mul_nonneg (hχnn _).1 (hρpos z hz).le
  have hVfin : volume V < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : Fin d → ℝ) r).measure_lt_top
  have hηint : IntegrableOn η V := hη.continuousOn.integrableOn_of_subset_isCompact
    (isCompact_closedBall (0 : Fin d → ℝ) r) measurableSet_ball ball_subset_closedBall hVfin.ne
  let μχ := μ.withDensity fun y => ENNReal.ofReal (χ y)
  let ν := (volume.restrict V).withDensity fun z => ENNReal.ofReal (η z)
  letI : IsFiniteMeasure μχ := isFiniteMeasure_withDensity_ofReal
    (χ.continuous.integrable_of_hasCompactSupport hχcomp).hasFiniteIntegral
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hηint.hasFiniteIntegral
  have hμχν : μχ = ν.map P := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    change (∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (χ y))) =
      ∫ y, φ y ∂ν.map P
    have hφ : AEStronglyMeasurable (fun y : G => φ y) (ν.map P) :=
      (show Continuous (fun y : G => φ y) from φ.continuous).aestronglyMeasurable
    rw [integral_withDensity_eq_integral_toReal_smul χ.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_map hP.aemeasurable hφ]
    change (∫ y, (ENNReal.ofReal (χ y)).toReal • φ y ∂μ) =
      ∫ z, φ (P z) ∂(volume.restrict V).withDensity (fun z => ENNReal.ofReal (η z))
    rw [integral_withDensity_eq_integral_toReal_smul hη.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hL : (fun y => (ENNReal.ofReal (χ y)).toReal • φ y) = fun y => χ y * φ y := by
      funext y
      rw [ENNReal.toReal_ofReal (hχnn y).1, smul_eq_mul]
    rw [hL]
    have hR : (∫ z in V, (ENNReal.ofReal (η z)).toReal • φ (P z)) =
        ∫ z in V, (χ (P z) * φ (P z)) * ρ z := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      change (ENNReal.ofReal (η z)).toReal • φ (P z) = (χ (P z) * φ (P z)) * ρ z
      rw [ENNReal.toReal_ofReal (hηnn z hz), smul_eq_mul]
      dsimp [η]
      ring
    rw [hR]
    let ψ : G → ℂ := fun y => ((χ y * φ y : ℝ) : ℂ)
    have hψ : Continuous ψ :=
      Complex.continuous_ofReal.comp (χ.continuous.mul φ.continuous)
    have hsupp : tsupport ψ ⊆ tsupport χ := by
      apply closure_mono
      intro y hy
      simp only [Function.mem_support, ψ, Complex.ofReal_ne_zero] at hy
      exact (mul_ne_zero_iff.mp hy).1
    have hψcomp : HasCompactSupport ψ := hχcomp.of_isClosed_subset isClosed_closure hsupp
    have hψi := hint ψ hψ hψcomp (hsupp.trans hχsupp)
    apply Complex.ofReal_injective
    simpa only [ψ, ← Complex.ofReal_mul, integral_complex_ofReal] using hψi
  refine ⟨r / 2, ρ, half_pos hr, hρ, fun z hz => hρpos z
    ((ball_subset_ball (half_le_self hr.le)) hz), fun S hS hSsmall => ?_⟩
  have hSV : S ⊆ V := hSsmall.trans (ball_subset_ball (half_le_self hr.le))
  let T := P '' S
  have hTo : IsOpen T := himage_open hS hSV
  have hTK : T ⊆ K := image_mono (hSsmall.trans ball_subset_closedBall)
  have hpre : P ⁻¹' T ∩ V = S := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, heq⟩, hz⟩
      have hzy : y = z := by
        exact (hleft y (hSV hy)).2.symm.trans ((congrArg c heq).trans (hleft z hz).2)
      exact hzy ▸ hy
    · intro hz
      exact ⟨⟨z, hz, rfl⟩, hSV hz⟩
  have hdensity : μχ T = μ T := by
    rw [withDensity_apply _ hTo.measurableSet]
    calc
      _ = ∫⁻ y in T, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hTo.measurableSet] with y hy
        rw [hχone (hTK hy)]
        norm_num
      _ = μ T := by simp
  refine ⟨hTo, ?_⟩
  change (μ T).toReal = _
  rw [← hdensity, hμχν, map_apply hP.measurable hTo.measurableSet]
  change ((volume.restrict V).withDensity (fun z => ENNReal.ofReal (η z)) (P ⁻¹' T)).toReal = _
  rw [withDensity_apply _ (hP.measurable hTo.measurableSet),
    Measure.restrict_restrict (hP.measurable hTo.measurableSet), hpre]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    have hzK : P z ∈ K := hTK ⟨z, hz, rfl⟩
    simp [η, hχone hzK]
  · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact (hρpos z (hSV hz)).le
  · exact hρ.continuous.aestronglyMeasurable

end Langlands.LinearLieGroup
