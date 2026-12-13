import Langlands.HarmonicAnalysis.Distribution.ProductFactorLocalDensity
import Langlands.Representation.Archimedean.HarishChandraLocallyIntegrableChart
import Batteries.Tactic.OpenPrivate

/-! # Local representation from an exponential slice density -/

noncomputable section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis

open private integrable_mul_of_tsupport_subset from
  Langlands.Representation.Archimedean.HarishChandraLocallyIntegrableChart

section Coordinate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [NormedSpace ℝ X] in
private theorem locallyIntegrableOn_continuousOn_mul [LocallyCompactSpace X]
    {ν : Measure X} {U : Opens X} {v c : X → ℂ}
    (hv : LocallyIntegrableOn v U ν) (hc : ContinuousOn c U) :
    LocallyIntegrableOn (fun x => c x * v x) U ν := by
  intro x hx
  obtain ⟨K, hKn, hKU, hK⟩ := local_compact_nhds (U.isOpen.mem_nhds hx)
  exact ⟨K, nhdsWithin_le_nhds hKn,
    IntegrableOn.continuousOn_mul (hc.mono hKU) (hv.integrableOn_compact_subset hKU hK) hK⟩

private theorem isLocallyIntegrableCoordinateDensity_of_realTests
    {Ω : Opens X} {ν : Measure X} {P : Set X} {v : X → ℂ}
    {T : 𝓓(Ω, ℂ) →L[ℂ] ℂ}
    (hT : IsLocallyIntegrableRealTestDensity ν (complexDistributionRealTests T) P v) :
    IsLocallyIntegrableCoordinateDensity ν T P v := by
  refine ⟨hT.1, hT.2.1, fun f hf => ?_⟩
  let re := TestFunction.postcompCLM Complex.reCLM f
  let im := TestFunction.postcompCLM Complex.imCLM f
  have hre : tsupport re ⊆ P := (tsupport_comp_subset Complex.reCLM.map_zero (f : X → ℂ)).trans hf
  have him : tsupport im ⊆ P := (tsupport_comp_subset Complex.imCLM.map_zero (f : X → ℂ)).trans hf
  have he : f = TestFunction.postcompCLM Complex.ofRealCLM re +
      Complex.I • TestFunction.postcompCLM Complex.ofRealCLM im := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (f x)).symm
  have hi (g : 𝓓(Ω, ℝ)) (hg : tsupport g ⊆ P) : Integrable (fun x => (g x : ℂ) * v x) ν :=
    integrable_mul_of_tsupport_subset hT.2.1 (Complex.continuous_ofReal.comp g.continuous)
      (g.hasCompactSupport.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero (g : X → ℝ)).trans hg)
  have heval (x : X) : f x * v x = (re x : ℂ) * v x + Complex.I * ((im x : ℂ) * v x) := by
    have h := DFunLike.congr_fun he x
    change f x = (re x : ℂ) + Complex.I * (im x : ℂ) at h
    rw [h, add_mul, mul_assoc]
  calc
    T f = (∫ x, (re x : ℂ) * v x ∂ν) + Complex.I * (∫ x, (im x : ℂ) * v x ∂ν) := by
      rw [he, map_add, map_smul, ← complexDistributionRealTests_apply, ← complexDistributionRealTests_apply,
        hT.2.2 re hre, hT.2.2 im him, smul_eq_mul]
    _ = ∫ x, f x * v x ∂ν := by
      simp_rw [heval]
      rw [integral_add (hi re hre) ((hi im him).const_mul Complex.I), integral_const_mul]

end Coordinate

/-- The product of fixed-space Haar measure and Lebesgue measure in the
orbit coordinates, transported to the order used by the exponential chart. -/
def exponentialSliceProductMeasure {O Z : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]
    [MeasurableSpace O] [MeasurableSpace Z] {d : ℕ}
    (k : (Fin d → ℝ) ≃L[ℝ] O) (ν : Measure Z) : Measure (O × Z) :=
  (ν.prod volume).map (fun q : Z × (Fin d → ℝ) => (k q.2, q.1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev representativeFixedModule (a : G) : Submodule ℝ E :=
  (realAdjointFixedSubalgebra I a).toSubmodule

local notation "Fixed(" a ")" => representativeFixedModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

set_option maxHeartbeats 4800000 in
/-- A locally integrable density of the normalized slice factor gives a
Haar representative on a neighborhood of the base element. -/
theorem exists_localHaarRepresentative_of_exponentialSliceFactorDensity
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (e : PartialDiffeomorph 𝓘(ℝ, Params(a)) I Params(a) G ∞) (hzero : 0 ∈ e.source)
    (hx : e.target ⊆ (extChartAt I a).source)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (L : Params(a) ≃L[ℝ] E)
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    (hρ : ContDiffOn ℝ ∞ (fixedExponentialSliceDensity I a L)
      (localCoordinateDomain I a e.toOpenPartialHomeomorph))
    (hpos : ∀ p ∈ localCoordinateDomain I a e.toOpenPartialHomeomorph,
      0 < fixedExponentialSliceDensity I a L p)
    {d : ℕ} (k : (Fin d → ℝ) ≃L[ℝ] Orbit(a)) {r : ℝ} (hr : 0 < r)
    {U W : Opens Fixed(a)} (hWU : W ≤ U) (hW : 0 ∈ W)
    {J : 𝓓(productTestDomain U (openIntervalBox d (-r) r), ℝ) →L[ℝ]
      𝓓(localCoordinateDomain I a e.toOpenPartialHomeomorph, ℝ)}
    {S : 𝓓'(U, ℂ)}
    (hJ : ∀ f z t, J f (k t, z) = f (z, t))
    (hS : ∀ f, normalizedConjugationCoordinateDistribution I a e.toOpenPartialHomeomorph
      e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f))
    (ν : Measure Fixed(a)) [ν.IsAddHaarMeasure] {v : Fixed(a) → ℂ}
    (hv : IsLocallyIntegrableRealTestDensity ν S W v) :
    ∃ V : Opens G, a ∈ V ∧ ∃ η : G → ℂ, IsLocalHaarRepresentativeOn I μ D V η := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let e₀ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I a e₀
  let C := normalizedConjugationCoordinateDistribution I a e₀ e.contMDiffOn_invFun hD hρ hpos
  let Box := openIntervalBox d (-r) r
  let Q : Opens Orbit(a) := ⟨k.symm ⁻¹' (Box : Set (Fin d → ℝ)), Box.isOpen.preimage k.symm.continuous⟩
  let P₀ := productTestDomain Q W
  let P := P₀ ⊓ Ω
  have hΩ : (Ω : Set Params(a)) = e₀.source := coe_localCoordinateDomain_eq_source I a e₀ hx
  let K := (ContinuousLinearEquiv.prodComm ℝ Fixed(a) (Fin d → ℝ)).trans
    (k.prodCongr (ContinuousLinearEquiv.refl ℝ Fixed(a)))
  have hK : K ⁻¹' (P₀ : Set Params(a)) = (productTestDomain W Box : Set (Fixed(a) × (Fin d → ℝ))) := by
    ext p
    change (k.symm (k p.2) ∈ Box ∧ p.1 ∈ W) ↔ (p.1 ∈ W ∧ p.2 ∈ Box)
    rw [k.symm_apply_apply, and_comm]
  let σ := exponentialSliceProductMeasure k ν
  have hσ : σ = (ν.prod volume).map K := rfl
  let : σ.IsAddHaarMeasure := hσ.symm ▸ ContinuousLinearEquiv.isAddHaarMeasure_map K (ν.prod volume)
  let v₀ (p : Params(a)) := v p.2
  have hv₀ : Measurable v₀ := hv.1.comp measurable_snd
  have hvP : LocallyIntegrableOn v₀ P σ := by
    intro p hp
    let M := K.toHomeomorph.toMeasurableEquiv
    have hM : MeasurePreserving K.symm σ (ν.prod volume) :=
      hσ.symm ▸ (M.measurePreserving_symm (ν.prod volume))
    have hM' : MeasurableEmbedding K.symm := M.symm.measurableEmbedding
    have hp' : K.symm p ∈ productTestDomain W Box := by
      change K.symm p ∈ (productTestDomain W Box : Set _)
      rw [← hK]
      change K (K.symm p) ∈ (P₀ : Set Params(a))
      rw [K.apply_symm_apply]
      exact hp.1
    have hl := locallyIntegrableOn_fst_prod (V := Box) (ν := (volume : Measure (Fin d → ℝ))) hv.2.1
    obtain ⟨s, hs, hi⟩ := hl (K.symm p) hp'
    have hs' : s ∈ 𝓝 (K.symm p) := ((productTestDomain W Box).isOpen.nhdsWithin_eq hp') ▸ hs
    refine ⟨K.symm ⁻¹' s, nhdsWithin_le_nhds (K.symm.continuous.continuousAt hs'), ?_⟩
    exact (hM.integrableOn_comp_preimage hM').mpr hi
  have hCden : IsLocallyIntegrableRealTestDensity σ C P v₀ := by
    refine ⟨hv₀, hvP, fun f hf => ?_⟩
    let f₀ : 𝓓(P₀, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf.trans inter_subset_left⟩
    let g₀ := openLinearTestPullbackCLM K hK f₀
    have hWB : productTestDomain W Box ≤ productTestDomain U Box := fun _ hp => ⟨hWU hp.1, hp.2⟩
    let g : 𝓓(productTestDomain U Box, ℝ) := TestFunction.monoCLM ℝ g₀
    have hg : (g : Fixed(a) × (Fin d → ℝ) → ℝ) = g₀ := by simp [g, hWB]
    have hJg : J g = f := by
      ext p
      have h := hJ g p.2 (k.symm p.1)
      rw [k.apply_symm_apply] at h
      change J g (p.1, p.2) = f p
      rw [h, hg, openLinearTestPullbackCLM_apply]
      change f (k (k.symm p.1), p.2) = f p
      rw [k.apply_symm_apply]
    let b := productFiberIntegralTest volume g₀
    let b₀ : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ b
    have hb : (b₀ : Fixed(a) → ℝ) = b := by simp [b₀, hWU]
    have hgb : productFiberIntegralTest volume g = b₀ := by
      ext z
      rw [congrFun hb z, productFiberIntegralTest_apply]
      change (∫ t, g (z, t)) = ∫ t, g₀ (z, t)
      simp only [hg]
    calc
      C f = S b₀ := by
        have h := hS g
        change C (J g) = _ at h
        rwa [hJg, hgb] at h
      _ = ∫ z, (b z : ℂ) * v z ∂ν := by
        have h := hv.2.2 b₀ (by rw [hb]; exact b.tsupport_subset)
        simpa only [hb] using h
      _ = ∫ q, (g₀ q : ℂ) * v q.1 ∂(ν.prod volume) :=
        integral_productFiberIntegralTest_mul hv.2.1 g₀
      _ = ∫ p, (f p : ℂ) * v₀ p ∂σ := by
        have hmf : StronglyMeasurable (fun p => (f p : ℂ) * v₀ p) :=
          ((Complex.continuous_ofReal.comp f.continuous).measurable.mul hv₀).stronglyMeasurable
        rw [hσ, integral_map_of_stronglyMeasurable K.continuous.measurable hmf]
        simp only [g₀, openLinearTestPullbackCLM_apply]
        rfl
  let ρ := fixedExponentialSliceDensity I a L
  have hρC : Continuous ρ :=
    (contDiff_continuousLinearMap_det.comp (contDiff_const.clm_comp
      (contDiff_rightCoordinateDerivative I (contMDiff_fixedExponentialConjugationSlice I a)))).continuous.abs
  let v₁ (p : Params(a)) := (ρ p : ℂ) * v₀ p
  let T := hD.1.localCoordinatesCLM I a e₀ e.contMDiffOn_invFun
  have hT : IsLocallyIntegrableRealTestDensity σ (complexDistributionRealTests T) P v₁ := by
    have hcont : Continuous (fun p => (ρ p : ℂ)) := Complex.continuous_ofReal.comp hρC
    refine ⟨hcont.measurable.mul hv₀, locallyIntegrableOn_continuousOn_mul hvP hcont.continuousOn,
      fun f hf => ?_⟩
    let g := localScalarMultiplierCLM hρ f
    have hg : tsupport g ⊆ tsupport f := tsupport_mul_subset_left
    have he := localDensityNormalizedDistribution_eval_mul hρ hpos (complexDistributionRealTests T) f
    change C g = _ at he
    rw [← he, hCden.2.2 g (hg.trans hf)]
    simp only [g, localScalarMultiplierCLM_apply, Complex.ofReal_mul, mul_assoc, v₁, ρ]
  obtain ⟨c, hc, hμ⟩ := exists_haar_restrict_eq_smul_rightCoordinateMeasure I L σ μ e₀
    (contMDiff_fixedExponentialConjugationSlice I a) hφ e.contMDiffOn_toFun
    e.contMDiffOn_invFun ⟨0, hzero⟩ (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass)
  have hP : (P : Set Params(a)) ⊆ e₀.source := fun _ hp => hΩ ▸ hp.2
  obtain ⟨η, _, hη⟩ := exists_localHaarRepresentative_of_coordinateDensity I μ a e₀ hx
    e.contMDiffOn_toFun e.contMDiffOn_invFun (contMDiff_fixedExponentialConjugationSlice I a)
    hφ L σ c hc hμ hD.1 P hP v₁
    (isLocallyIntegrableCoordinateDensity_of_realTests hT)
  have hQ : (0 : Orbit(a)) ∈ Q := by
    change k.symm 0 ∈ Box
    rw [map_zero, mem_openIntervalBox]
    exact fun _ => ⟨neg_lt_zero.mpr hr, hr⟩
  have he0 : e₀ 0 = a := by
    change e 0 = a
    rw [← hφ hzero]
    change boundarylessExponential I 0 * (a * boundarylessExponential I 0) *
      (boundarylessExponential I 0)⁻¹ = a
    simp [boundarylessExponential_zero]
  refine ⟨⟨e₀ '' (P : Set Params(a)), e₀.isOpen_image_of_subset_source P.isOpen hP⟩, ?_, η, hη⟩
  exact ⟨0, ⟨⟨hQ, hW⟩, hΩ.symm ▸ hzero⟩, he0⟩

end Langlands.Archimedean
