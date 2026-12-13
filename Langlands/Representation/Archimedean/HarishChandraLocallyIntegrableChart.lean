import Langlands.Representation.Archimedean.HarishChandraLocalHaarRepresentative
import Langlands.Representation.Archimedean.RightCoordinateHaarMeasure

/-! # Locally integrable coordinate densities and Haar representatives -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

/-- A locally integrable coordinate density pairs with the complex
tests supported in the specified subset of the coordinate domain. -/
def IsLocallyIntegrableCoordinateDensity {Ω : Opens F} (σ : Measure F)
    (D : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (V : Set F) (v : F → ℂ) : Prop :=
  Measurable v ∧ LocallyIntegrableOn v V σ ∧ ∀ f : 𝓓(Ω, ℂ),
    tsupport (f : F → ℂ) ⊆ V → D f = ∫ p, f p * v p ∂σ

variable [BorelSpace F]

omit [NormedSpace ℝ F] in
private theorem integrable_mul_of_tsupport_subset {σ : Measure F} {V : Set F} {v u : F → ℂ}
    (hv : LocallyIntegrableOn v V σ) (hu : Continuous u) (huc : HasCompactSupport u)
    (huV : tsupport u ⊆ V) : Integrable (fun p => u p * v p) σ := by
  have hK : IsCompact (tsupport u) := huc
  have hvK := hv.integrableOn_compact_subset huV hK
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport u) ?_).mp
  · exact hvK.smul_of_top_right (hu.memLp_top_of_hasCompactSupport huc _)
  · exact (support_mul_subset_left _ _).trans (subset_tsupport u)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ F]

set_option maxHeartbeats 2600000 in
/-- Transport a locally integrable coordinate density by a chart whose
right coordinate measure is proportional to the Haar measure. -/
theorem exists_localHaarRepresentative_of_coordinateDensity
    (μ : Measure G) (x : G) (e : OpenPartialHomeomorph F G)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    {param : F → G} (hparam : ContMDiff 𝓘(ℝ, F) I ∞ param) (hpe : EqOn param e e.source)
    (L : F ≃L[ℝ] E) (σ : Measure F) (c : NNReal) (hc : 0 < c)
    (hμ : μ.restrict e.target = c • rightCoordinateMeasure I L σ e param)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsDistribution D)
    (V : Opens F) (hV : (V : Set F) ⊆ e.source) (v : F → ℂ)
    (hv : IsLocallyIntegrableCoordinateDensity σ (hD.localCoordinatesCLM I x e hs) V v) :
    ∃ Θ : G → ℂ, Measurable Θ ∧ IsLocalHaarRepresentativeOn I μ D (e '' (V : Set F)) Θ := by
  classical
  let : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let ρ := rightCoordinateDensity I L param
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e he hs hpe
  have hρpos (p : F) (hp : p ∈ e.source) : 0 < ρ p :=
    rightCoordinateDensity_pos I L (hloc ⟨p, hp⟩)
  have hρn (p : F) : 0 ≤ ρ p := abs_nonneg _
  have hρC : Continuous ρ :=
    (contDiff_continuousLinearMap_det.comp
      (contDiff_const.clm_comp (contDiff_rightCoordinateDerivative I hparam))).continuous.abs
  let p₀ := e.target.piecewise e.symm (fun _ => (0 : F))
  have hp₀ : Measurable p₀ :=
    e.continuousOn_invFun.measurable_piecewise continuous_const.continuousOn e.open_target.measurableSet
  let Θ (y : G) := v (p₀ y) / (((c : ℝ) : ℂ) * (ρ (p₀ y) : ℂ))
  have hΘ : Measurable Θ :=
    (hv.1.comp hp₀).div (measurable_const.mul (Complex.measurable_ofReal.comp (hρC.measurable.comp hp₀)))
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let W := e '' (V : Set F)
  have hW : IsOpen W := e.isOpen_image_of_subset_source V.isOpen hV
  have hWe : W ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hV hp)
  have htests (f : ManifoldTestFunction I G) (hf : tsupport (f : G → ℂ) ⊆ W) :
      Integrable (fun y => (f : G → ℂ) y * Θ y) μ ∧
        D f = ∫ y, (f : G → ℂ) y * Θ y ∂μ := by
    let u := localCoordinatesPullback I x e hx he f (hf.trans hWe)
    have hu : tsupport (u : F → ℂ) ⊆ V := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := tsupport_localCoordinatesPullback I x e hx he f (hf.trans hWe) hp
      obtain ⟨q, hq, rfl⟩ := hf hy
      rwa [e.left_inv (hV hq)]
    have hTest : D f = ∫ p, u p * v p ∂σ := by
      have h := hv.2.2 u hu
      rw [IsDistribution.localCoordinatesCLM_apply] at h
      change D (ofLocalCoordinates I x e hs (localCoordinatesPullback I x e hx he f (hf.trans hWe))) =
        ∫ p, u p * v p ∂σ at h
      rwa [ofLocalCoordinates_localCoordinatesPullback] at h
    let w (y : G) := (f : G → ℂ) y * Θ y
    have hw : Measurable w := f.contMDiff.continuous.measurable.mul hΘ
    have hws : support w ⊆ e.target := (support_mul_subset_left _ _).trans
      ((subset_tsupport (f : G → ℂ)).trans (hf.trans hWe))
    have huw : (fun p => ρ p • w (param p)) =ᵐ[σ.restrict e.source]
        fun p => (((c : ℝ) : ℂ)⁻¹) * (u p * v p) := by
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with p hp
      have huval : u p = (f : G → ℂ) (e p) :=
        localCoordinatesPullback_apply_of_mem I x e hx he f (hf.trans hWe) hp
      have h₀ : p₀ (e p) = p := by
        exact (piecewise_eq_of_mem _ _ _ (e.map_source hp)).trans (e.left_inv hp)
      simp only [w, Θ, hpe hp, h₀, huval, Complex.real_smul]
      have hρ' : (ρ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρpos p hp).ne'
      field_simp [hc', hρ']
    have huI := integrable_mul_of_tsupport_subset hv.2.1 u.continuous u.hasCompactSupport hu
    have hwi : Integrable w μ := by
      apply (integrableOn_iff_integrable_of_support_subset hws).mp
      rw [IntegrableOn, hμ]
      change Integrable w ((c : ℝ≥0∞) • rightCoordinateMeasure I L σ e param)
      rw [integrable_smul_measure (by exact_mod_cast hc.ne') ENNReal.coe_ne_top, rightCoordinateMeasure,
        integrable_map_measure hw.stronglyMeasurable.aestronglyMeasurable
          hparam.continuous.measurable.aemeasurable,
        integrable_withDensity_iff_integrable_smul' hρC.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [Function.comp_apply, ENNReal.toReal_ofReal (hρn _)]
      exact (huI.const_mul (((c : ℝ) : ℂ)⁻¹)).integrableOn.congr huw.symm
    refine ⟨hwi, hTest.trans ?_⟩
    symm
    calc
      (∫ y, w y ∂μ) = ∫ y in e.target, w y ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
          notMem_support.mp (fun h => hy (hws h))).symm
      _ = c • ∫ p in e.source, ρ p • w (param p) ∂σ := by
        rw [hμ, integral_smul_nnreal_measure, rightCoordinateMeasure,
          integral_map_of_stronglyMeasurable hparam.continuous.measurable hw.stronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul₀ hρC.measurable.ennreal_ofReal.aemeasurable
            (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [ρ, rightCoordinateDensity, ENNReal.toReal_ofReal (abs_nonneg _)]
      _ = ∫ p in e.source, u p * v p ∂σ := by
        rw [integral_congr_ae huw, integral_const_mul, NNReal.smul_def, Complex.real_smul, ← mul_assoc,
          mul_inv_cancel₀ hc', one_mul]
      _ = ∫ p, u p * v p ∂σ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro p hp
        have hnot : p ∉ localCoordinateDomain I x e := fun h => hp h.1
        rw [show u p = 0 from u.zero_on_compl hnot, zero_mul]
  refine ⟨Θ, hΘ, ?_, htests⟩
  intro y hy
  obtain ⟨K, hKy, hKW, hK⟩ := local_compact_nhds (hW.mem_nhds hy)
  have hyK : ({y} : Set G) ⊆ interior K := singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hKy)
  obtain ⟨χ, hχone, hχzero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I isClosed_singleton hyK (n := ⊤)
  rw [nhdsSet_singleton] at hχone
  let f₀ (z : G) := (χ z : ℂ)
  have hfK : tsupport f₀ ⊆ K := closure_minimal (fun z hz => by
    by_contra hn
    exact hz (by simp [f₀, hχzero z hn])) hK.isClosed
  let f : ManifoldTestFunction I G :=
    ⟨f₀, Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff,
      hK.of_isClosed_subset (isClosed_tsupport _) hfK⟩
  have hi := (htests f (hfK.trans hKW)).1
  let U := {z : G | χ z = 1}
  have hU : MeasurableSet U := (isClosed_eq χ.contMDiff.continuous continuous_const).measurableSet
  refine ⟨U, nhdsWithin_le_nhds hχone, hi.integrableOn.congr_fun (fun z hz => ?_) hU⟩
  change χ z = 1 at hz
  change (χ z : ℂ) * Θ z = Θ z
  rw [hz, Complex.ofReal_one, one_mul]

end Langlands.Archimedean
