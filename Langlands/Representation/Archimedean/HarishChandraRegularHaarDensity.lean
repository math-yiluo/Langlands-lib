import Langlands.Analysis.LocalEllipticDistributionRegularity
import Langlands.Analysis.ManifoldTestCoordinatePullback
import Langlands.Representation.Archimedean.HarishChandraEllipticCoordinateEquation
import Langlands.Representation.Archimedean.HarishChandraRegularDistributionDescent
import Langlands.Representation.Archimedean.RightCoordinateHaarMeasure

/-! # Smooth Haar densities on the Harish-Chandra regular set -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
  Langlands.Geometry.Manifold MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Every point of the set has an open neighborhood where the distribution
is integration of the test against a smooth density for `μ`. -/
def HasSmoothLocalHaarDensityOn (D : ManifoldTestFunction I G →ₗ[ℂ] ℂ)
    (μ : Measure G) (U : Set G) : Prop :=
  ∀ x ∈ U, ∃ V : Opens G, x ∈ V ∧ (V : Set G) ⊆ U ∧
    ∃ Θ : G → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ V ∧
      ∀ f : ManifoldTestFunction I G, tsupport (f : G → ℂ) ⊆ V →
        Integrable (fun y ↦ f.val y * Θ y) μ ∧ D f = ∫ y, f.val y * Θ y ∂μ

section Chart

variable {d : ℕ}
local notation "F" => EuclideanSpace ℝ (Fin d)

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
private theorem exists_chartHaarDensity
    (μ : Measure G) [μ.IsHaarMeasure] (x : G) (e : OpenPartialHomeomorph F G)
    (hx : e.target ⊆ (extChartAt I x).source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
    {param : F → G} (hparam : ContMDiff 𝓘(ℝ, F) I ∞ param) (hpe : EqOn param e e.source)
    (L : F ≃L[ℝ] E) (c : NNReal) (hc : 0 < c)
    (hμ : μ.restrict e.target = c • rightCoordinateMeasure I L volume e param)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsDistribution D)
    (V : Opens F) (hV : (V : Set F) ⊆ e.source) (v : F → ℂ) (hv : ContDiff ℝ ∞ v)
    (hDensity : ∀ f : 𝓓(localCoordinateDomain I x e, ℂ), tsupport (f : F → ℂ) ⊆ V →
      hD.localCoordinatesCLM I x e hs f = ∫ p, f p * v p) :
    ∃ Θ : G → ℂ, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ (e '' (V : Set F)) ∧
      ∀ f : ManifoldTestFunction I G, tsupport (f : G → ℂ) ⊆ e '' (V : Set F) →
        Integrable (fun y ↦ f.val y * Θ y) μ ∧ D f = ∫ y, f.val y * Θ y ∂μ := by
  let ρ := rightCoordinateDensity I L param
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e he hs hpe
  have hρ := contDiffOn_rightCoordinateDensity I L hparam hloc
  have hρpos (p : F) (hp : p ∈ e.source) : 0 < ρ p :=
    rightCoordinateDensity_pos I L (hloc ⟨p, hp⟩)
  have hρC : Continuous ρ :=
    (contDiff_continuousLinearMap_det.comp
      (contDiff_const.clm_comp (contDiff_rightCoordinateDerivative I hparam))).continuous.abs
  let Θ (y : G) := v (e.symm y) / (((c : ℝ) : ℂ) * (ρ (e.symm y) : ℂ))
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hΘ : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ Θ e.target := by
    have hd : ContDiffOn ℝ ∞ (fun p ↦ ((c : ℝ) : ℂ) * (ρ p : ℂ)) e.source :=
      contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hρ)
    have hr : ContDiffOn ℝ ∞ (fun p ↦ v p / (((c : ℝ) : ℂ) * (ρ p : ℂ))) e.source := by
      simp only [div_eq_mul_inv]
      exact hv.contDiffOn.mul (hd.inv
        (fun p hp ↦ mul_ne_zero hc' (Complex.ofReal_ne_zero.mpr (hρpos p hp).ne')))
    exact hr.contMDiffOn.comp hs (fun _ hp ↦ e.map_target hp)
  have hVe : e '' (V : Set F) ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hV hp)
  refine ⟨Θ, hΘ.mono hVe, fun f hf ↦ ?_⟩
  let u := localCoordinatesPullback I x e hx he f (hf.trans hVe)
  have hu : tsupport (u : F → ℂ) ⊆ V := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := tsupport_localCoordinatesPullback I x e hx he f (hf.trans hVe) hp
    obtain ⟨q, hq, rfl⟩ := hf hy
    rwa [e.left_inv (hV hq)]
  have hTest : D f = ∫ p, u p * v p := by
    have h := hDensity u hu
    rw [IsDistribution.localCoordinatesCLM_apply] at h
    change D (ofLocalCoordinates I x e hs (localCoordinatesPullback I x e hx he f (hf.trans hVe))) =
      ∫ p, u p * v p at h
    rwa [ofLocalCoordinates_localCoordinatesPullback] at h
  let w (y : G) := f.val y * Θ y
  have hzero (y : G) (hy : y ∉ e.target) : w y = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := (f : G → ℂ))
      (fun h ↦ hy (hVe (hf h)))
    simp only [w, h, zero_mul]
  have hw : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ e.target
    · exact f.contMDiff.continuous.continuousAt.mul
        (hΘ.continuousOn.continuousAt (e.open_target.mem_nhds hy))
    · have hnot : y ∈ (tsupport (f : G → ℂ))ᶜ := fun h ↦ hy (hVe (hf h))
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport (f := (f : G → ℂ))).isOpen_compl.mem_nhds hnot] with z hz
      simp [w, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨hw.integrable_of_hasCompactSupport f.hasCompactSupport.mul_right, hTest.trans ?_⟩
  symm
  calc
    (∫ y, w y ∂μ) = ∫ y in e.target, w y ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = c • ∫ p in e.source, ρ p • w (param p) := by
      rw [hμ, integral_smul_nnreal_measure, rightCoordinateMeasure,
        integral_map_of_stronglyMeasurable hparam.continuous.measurable hw.stronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀
          hρC.measurable.ennreal_ofReal.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ρ, rightCoordinateDensity, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = ∫ p in e.source, u p * v p := by
      rw [NNReal.smul_def, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with p hp
      have hval : u p = f.val (e p) :=
        localCoordinatesPullback_apply_of_mem I x e hx he f (hf.trans hVe) hp
      rw [hval]
      simp only [w, Θ, hpe hp, e.left_inv hp, Complex.real_smul]
      have hρ' : (ρ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρpos p hp).ne'
      field_simp [hc', hρ']
    _ = ∫ p, u p * v p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      have hnot : p ∉ localCoordinateDomain I x e := fun h ↦ hp h.1
      have hval : u p = 0 := u.zero_on_compl hnot
      rw [hval, zero_mul]

end Chart

local notation "F" => EuclideanSpace ℝ (Fin (finrank ℝ E))
local notation "Parameters(" g ")" =>
  LinearMap.range (conjugationDifference I g) × LinearMap.ker (conjugationDifference I g)

/-- Invariant eigendistributions on groups of the Harish-Chandra class have
smooth Haar densities locally throughout the regular set. -/
theorem IsHarishChandraInvariantEigendistribution.hasSmoothLocalHaarDensityOn_regular
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsHarishChandraInvariantEigendistribution I D) :
    HasSmoothLocalHaarDensityOn I D μ {g | IsHarishChandraRegular I g} := by
  intro g hg
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  obtain ⟨e₀, h₀, htarget, hfe₀⟩ := exists_regularConjugationPartialDiffeomorph I hG μ g hg
  let L : F ≃L[ℝ] E := (toEuclidean (E := E)).symm
  let L₀ : Parameters(g) ≃L[ℝ] E :=
    (Langlands.LinearAlgebra.rangeKerSliceEquiv (conjugationDifference I g)
      (isCompl_conjugationDifference_of_isHarishChandraRegular I hG μ g hg)).toContinuousLinearEquiv
  let A := L.trans L₀.symm
  let C : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Parameters(g)) F Parameters(g) ∞ :=
    A.toDiffeomorph.toPartialDiffeomorph
  let eD := C.trans e₀
  let e := eD.toOpenPartialHomeomorph
  have hsource : e.source = A ⁻¹' e₀.source := by
    change (univ ∩ A ⁻¹' e₀.source) = _
    exact univ_inter _
  have het : e.target = e₀.target := by
    change (e₀.target ∩ e₀.symm ⁻¹' univ) = _
    simp
  have hx : e.target ⊆ (extChartAt I g).source := het ▸ htarget.trans inter_subset_left
  let param := boundarylessConjugationSlice I g ∘ A
  have hparam : ContMDiff 𝓘(ℝ, F) I ∞ param :=
    (contMDiff_boundarylessConjugationSlice I g).comp A.contDiff.contMDiff
  have hpe : EqOn param e e.source := by
    intro p hp
    have hp' : p ∈ A ⁻¹' e₀.source := hsource ▸ hp
    exact hfe₀ hp'
  have h0 : (0 : F) ∈ e.source := by
    rw [hsource]
    simpa using h₀
  have h0g : e 0 = g := by
    rw [← hpe h0]
    simpa only [param, comp_apply, map_zero] using boundarylessConjugationSlice_zero I g
  have hregular : e.target ⊆ {y | IsHarishChandraRegular I y} :=
    het ▸ htarget.trans inter_subset_right
  obtain ⟨z, hz⟩ := hD.exists_ellipticCoordinateTestAction_eq_zero I g e
    eD.contMDiffOn_toFun eD.contMDiffOn_invFun hx hG
  let P := harishChandraEllipticCoordinateOperator (d := finrank ℝ E) I e hG z
  have hP (k) (w) : ContDiffOn ℝ ∞ (P.coefficient k w) (localCoordinateDomain I g e) :=
    (contDiffOn_harishChandraEllipticCoordinateOperator I e eD.contMDiffOn_toFun
      eD.contMDiffOn_invFun hG z k w).mono (fun _ hp ↦ hp.1)
  have hEll : P.IsEllipticOn e.source :=
    (isEllipticOn_harishChandraEllipticCoordinateOperator I e eD.contMDiffOn_toFun
      eD.contMDiffOn_invFun hG μ z).mono (fun p hp ↦ ⟨hp, hregular (e.map_source hp)⟩)
  have hdomain : e.source ⊆ (localCoordinateDomain I g e : Set F) := by
    rw [coe_localCoordinateDomain_eq_source I g e hx]
  obtain ⟨V, h0V, hV, v, hv, hDensity⟩ :=
    (P.hasSmoothLocalDensityOn_of_elliptic hP e.open_source hdomain hEll
      (hD.1.1.localCoordinatesCLM I g e eD.contMDiffOn_invFun) hz) 0 h0
  obtain ⟨c, hc, hμ⟩ := exists_haar_restrict_eq_smul_rightCoordinateMeasure I L volume μ e
    hparam hpe eD.contMDiffOn_toFun eD.contMDiffOn_invFun ⟨0, h0⟩
    (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hG)
  obtain ⟨Θ, hΘ, htests⟩ := exists_chartHaarDensity I μ g e hx eD.contMDiffOn_toFun
    eD.contMDiffOn_invFun hparam hpe L c hc hμ hD.1.1 V hV v hv (fun f hf ↦ (hDensity f hf).2)
  have himage : e '' (V : Set F) ⊆ {y | IsHarishChandraRegular I y} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hregular (e.map_source (hV hp))
  exact ⟨⟨e '' (V : Set F), e.isOpen_image_of_subset_source V.isOpen hV⟩,
    ⟨0, h0V, h0g⟩, himage, Θ, hΘ, htests⟩

open Langlands.Analysis.OperatorIdeals in
/-- Trace-class integrated actions give a character distribution with smooth
local Haar densities on the regular set. -/
theorem IrreducibleUnitaryHilbertRepresentation.hasSmoothLocalHaarDensityOn_characterTraceLinear
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation G K)
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    HasSmoothLocalHaarDensityOn I (π.characterTraceLinear I μ hTrace) μ
      {g | IsHarishChandraRegular I g} :=
  IsHarishChandraInvariantEigendistribution.hasSmoothLocalHaarDensityOn_regular I hG μ
    (π.isHarishChandraInvariantEigendistribution_characterTraceLinear I μ hG hTrace)

end Langlands.Archimedean
