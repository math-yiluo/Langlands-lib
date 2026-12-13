import Langlands.Representation.Archimedean.HarishChandraFixedSliceBound
import Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

/-! # The regular test formula on a weighted exponential slice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis

open private eqOn_of_supportedTest_integrals_eq from
  Langlands.Representation.Archimedean.HarishChandraRegularTraceRestriction
open private contDiffOn_inv_density from Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization
open private contMDiff_translatedCentralizerExponential from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceDensity
open private sliceDensity from Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

section Representative


omit [I.Boundaryless] [T2Space G] [SecondCountableTopology G] in
theorem measurable_regular_haar (μ : Measure G) [μ.IsHaarMeasure] {T : Test →ₗ[ℂ] ℂ} {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ T Reg Θ) : Measurable Θ := by
  classical
  have h : (Reg).piecewise Θ (fun _ => 0) = Θ := by
    funext x
    by_cases hx : x ∈ Reg
    · rw [piecewise_eq_of_mem _ _ _ hx]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact (hΘ.2.1 hx).symm
  rw [← h]
  exact hΘ.1.continuousOn.measurable_piecewise continuous_const.continuousOn
    (isOpen_setOf_isHarishChandraRegular I).measurableSet

/-- Conjugation invariance of the regular Haar representative in a general
boundaryless manifold model. -/
theorem conjugation_regular_haar (μ : Measure G) [μ.IsHaarMeasure] {T : Test →ₗ[ℂ] ℂ}
    (hG : IsHarishChandraClass (G := G) I) (hT : IsConjugationInvariantDistribution I T)
    {Θ : G → ℂ} (hΘ : IsSmoothHaarRepresentativeOn I μ T Reg Θ)
    (g y : G) (hg : g ∈ Reg) (hy : y * g * y⁻¹ ∈ Reg) :
    Θ (y * g * y⁻¹) = Θ g := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let k := (Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)
  let O := Reg ∩ k ⁻¹' Reg
  have hregOpen : IsOpen Reg := isOpen_setOf_isHarishChandraRegular I
  have hO : IsOpen O := hregOpen.inter (hregOpen.preimage k.continuous)
  have hμ : MeasurePreserving k μ μ :=
    ⟨k.continuous.measurable, map_conjugation_eq_of_harishChandraClass I hG μ y⟩
  have htest (φ : Test) (hφ : tsupport (φ : G → ℂ) ⊆ O) :
      Integrable (fun x => φ.val x * Θ (k x)) μ ∧ Integrable (fun x => φ.val x * Θ x) μ ∧
      (∫ x, φ.val x * Θ (k x) ∂μ) = ∫ x, φ.val x * Θ x ∂μ := by
    let ψ := conjugateManifoldTest I y⁻¹ φ
    have hψ : (ψ : G → ℂ) = (φ : G → ℂ) ∘ k.symm := by
      funext x
      change φ.val (y⁻¹ * x * (y⁻¹)⁻¹) = φ.val (y⁻¹ * (x * (y⁻¹)⁻¹))
      rw [mul_assoc]
    have hψk (x : G) : ψ.val (k x) = φ.val x := by
      rw [hψ, Function.comp_apply, k.symm_apply_apply]
    have hs : tsupport (ψ : G → ℂ) ⊆ Reg := by
      rw [hψ]
      intro x hx
      have hx' := hφ (tsupport_comp_subset_preimage (φ : G → ℂ) k.symm.continuous hx)
      exact k.apply_symm_apply x ▸ hx'.2
    obtain ⟨hψi, hψT⟩ := hΘ.2.2 ψ hs
    obtain ⟨hφi, hφT⟩ := hΘ.2.2 φ (hφ.trans Set.inter_subset_left)
    refine ⟨?_, hφi, ?_⟩
    · simpa only [Function.comp_def, hψk] using hμ.integrable_comp_of_integrable hψi
    · calc
        _ = ∫ x, ψ.val x * Θ x ∂μ := by
          simpa only [hψk] using hμ.integral_comp k.measurableEmbedding (fun x => ψ.val x * Θ x)
        _ = T ψ := hψT.symm
        _ = T φ := hT.2 y⁻¹ φ
        _ = _ := hφT
  have h₁ : ContinuousOn (Θ ∘ k) O :=
    hΘ.1.continuousOn.comp k.continuous.continuousOn (fun _ hx => hx.2)
  have h₂ : ContinuousOn Θ O := hΘ.1.continuousOn.mono (fun _ hx => hx.1)
  exact eqOn_of_supportedTest_integrals_eq I μ hO h₁ h₂ htest (show g ∈ O from ⟨hg, hy⟩)

end Representative
variable [MeasurableSpace E] [BorelSpace E]

private abbrev testFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => testFixedModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)
local notation "Regular(" a ")" => realAdjointRegularSet (realAdjointFixedSubalgebra I a)
local notation "slice(" a ")" => translatedCentralizerExponential I a

/-- Agreement near zero on tests supported in the regular part of a fixed slice. -/
def IsRegularSliceTestDensityNear (a : G) {U : Opens Fixed(a)} (ν : Measure Fixed(a))
    (T : 𝓓'(U, ℂ)) (v : Fixed(a) → ℂ) : Prop :=
  ∃ s ∈ 𝓝 (0 : Fixed(a)), ∀ f : 𝓓(U, ℝ), tsupport (f : Fixed(a) → ℝ) ⊆ s ∩ Regular(a) →
    T f = ∫ y, (f y : ℂ) * v y ∂ν

set_option maxHeartbeats 2400000 in
private theorem normalized_regular_integral
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (e : OpenPartialHomeomorph Params(a) G) (hx : e.target ⊆ (extChartAt I a).source)
    (hs : ContMDiffOn I 𝓘(ℝ, Params(a)) ∞ e.symm e.target)
    (hφ : EqOn (fixedExponentialConjugationSlice I a) e e.source)
    (L : Params(a) ≃L[ℝ] E)
    {D : Test →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)
    (hρ : ContDiffOn ℝ ∞ (fixedExponentialSliceDensity I a L) (localCoordinateDomain I a e))
    (hpos : ∀ p ∈ localCoordinateDomain I a e, 0 < fixedExponentialSliceDensity I a L p)
    {Θ : G → ℂ} (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ)
    (σ : Measure Params(a)) (c : NNReal)
    (hμ : μ.restrict e.target = c • rightCoordinateMeasure I L σ e (fixedExponentialConjugationSlice I a))
    (f : 𝓓(localCoordinateDomain I a e, ℝ))
    (hf : ∀ p ∈ tsupport (f : Params(a) → ℝ), IsHarishChandraRegular I (slice(a) p.2)) :
    normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos f =
      (c : ℝ) • ∫ p, (f p : ℂ) * Θ (slice(a) p.2) ∂σ := by
  let Ω := localCoordinateDomain I a e
  let ρ := rightCoordinateDensity I L (fixedExponentialConjugationSlice I a)
  let φ := fixedExponentialConjugationSlice I a
  have hΩ : (Ω : Set Params(a)) = e.source := coe_localCoordinateDomain_eq_source I a e hx
  let g := localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos) f
  let u := ofRealLocalCoordinates I a e hs g
  let w (y : G) := u.val y * Θ y
  have hu : tsupport (u : G → ℂ) ⊆ e '' tsupport (f : Params(a) → ℝ) :=
    (tsupport_ofRealLocalCoordinates_subset I a e hx hs g).trans (image_mono tsupport_mul_subset_left)
  have he (p : Params(a)) (hp : p ∈ tsupport (f : Params(a) → ℝ)) : p ∈ e.source :=
    hΩ ▸ f.tsupport_subset hp
  have hreg (p : Params(a)) (hp : p ∈ tsupport (f : Params(a) → ℝ)) : e p ∈ Reg := by
    change IsHarishChandraRegular I (e p)
    rw [← hφ (he p hp), IsHarishChandraRegular, fixedExponentialConjugationSlice,
      adjointGeneralizedFixedDimension_conjugation]
    exact hf p hp
  have htest := (hΘ.2.2 u (hu.trans (image_subset_iff.mpr hreg))).2
  have hw : Measurable w := u.contMDiff.continuous.measurable.mul (measurable_regular_haar I μ hΘ)
  have hρC : Continuous ρ :=
    (contDiff_continuousLinearMap_det.comp (contDiff_const.clm_comp
      (contDiff_rightCoordinateDerivative I (contMDiff_fixedExponentialConjugationSlice I a)))).continuous.abs
  change D u = _
  rw [htest]
  calc
    (∫ y, w y ∂μ) = ∫ y in e.target, w y ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hn : y ∉ tsupport (u : G → ℂ) := by
        intro h
        obtain ⟨p, hp, rfl⟩ := hu h
        exact hy (e.map_source (he p hp))
      simp only [w, image_eq_zero_of_notMem_tsupport hn, zero_mul]
    _ = c • ∫ p in e.source, ρ p • w (φ p) ∂σ := by
      rw [hμ, integral_smul_nnreal_measure, rightCoordinateMeasure,
        integral_map_of_stronglyMeasurable (contMDiff_fixedExponentialConjugationSlice I a).continuous.measurable
          hw.stronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hρC.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [φ, ρ, rightCoordinateDensity, ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = (c : ℝ) • ∫ p in e.source, (f p : ℂ) * Θ (slice(a) p.2) ∂σ := by
      rw [NNReal.smul_def]
      congr 1
      refine setIntegral_congr_fun e.open_source.measurableSet ?_
      intro p hp
      dsimp only [w, u, φ]
      rw [hφ hp, ofRealLocalCoordinates_apply I a e hx hs g hp]
      simp only [g, localScalarMultiplierCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul]
      by_cases h : p ∈ tsupport (f : Params(a) → ℝ)
      · have ht : Θ (e p) = Θ (slice(a) p.2) := by
          have hr := hreg p h
          rw [← hφ hp] at hr ⊢
          exact conjugation_regular_haar I μ hclass hD hΘ _ (boundarylessExponential I p.1) (hf p h) hr
        have hn : (ρ p : ℂ) ≠ 0 := by exact_mod_cast (hpos p (show p ∈ (Ω : Set Params(a)) from hΩ.symm ▸ hp)).ne'
        rw [ht]
        change (ρ p : ℂ) * (((f p : ℂ) * (ρ p : ℂ)⁻¹) * _) = _
        field_simp
      · simp [image_eq_zero_of_notMem_tsupport h]
    _ = _ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (mt (he p) hp), Complex.ofReal_zero, zero_mul])]

set_option maxHeartbeats 3700000 in
/-- The factor on the fixed slice, multiplied by its half-density, is represented
on regular tests near zero by the weighted restriction of the group density. -/
theorem exists_regularSliceTestDensityNear_of_smoothHaarRepresentative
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
    {U : Opens Fixed(a)}
    {J : 𝓓(productTestDomain U (openIntervalBox d (-r) r), ℝ) →L[ℝ]
      𝓓(localCoordinateDomain I a e.toOpenPartialHomeomorph, ℝ)}
    {S : 𝓓'(U, ℂ)}
    (hJ : ∀ f z t, J f (k t, z) = f (z, t))
    (hS : ∀ f, normalizedConjugationCoordinateDistribution I a e.toOpenPartialHomeomorph
      e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f))
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {V : Opens Fixed(a)} (hVU : V ≤ U)
    (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hσpos : ∀ z ∈ U, 0 < sliceDensity I a L z)
    (ν : Measure Fixed(a)) [ν.IsAddHaarMeasure] {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) :
    ∃ c : ℂ, IsRegularSliceTestDensityNear I a ν
      (restrictOpenDistribution hVU (exponentialSliceSquareRootDistribution I a L hσ hσpos S))
      (fixedSliceRegularDensity I a L c Θ) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  let e₀ := e.toOpenPartialHomeomorph
  let K := (ContinuousLinearEquiv.prodComm ℝ Fixed(a) (Fin d → ℝ)).trans
    (k.prodCongr (ContinuousLinearEquiv.refl ℝ Fixed(a)))
  let σ := exponentialSliceProductMeasure k ν
  have hσK : σ = (ν.prod volume).map K := rfl
  let : σ.IsAddHaarMeasure := hσK.symm ▸ ContinuousLinearEquiv.isAddHaarMeasure_map K (ν.prod volume)
  obtain ⟨c, _, hμ⟩ := exists_haar_restrict_eq_smul_rightCoordinateMeasure I L σ μ e₀
    (contMDiff_fixedExponentialConjugationSlice I a) hφ e.contMDiffOn_toFun
    e.contMDiffOn_invFun ⟨0, hzero⟩ (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass)
  let s := {z : Fixed(a) | IsHarishChandraRegular I (slice(a) z) ↔ z ∈ Regular(a)}
  have hs : s ∈ 𝓝 (0 : Fixed(a)) :=
    eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass I hclass μ a ha
  refine ⟨((c : ℝ) : ℂ), s, hs, ?_⟩
  let δ := fixedExponentialSliceHalfDensity I a L
  have hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hσpos z hz).ne'
  let Box := openIntervalBox d (-r) r
  have hBox : (0 : Fin d → ℝ) ∈ Box :=
    mem_openIntervalBox.mpr (fun _ => ⟨neg_lt_zero.mpr hr, hr⟩)
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest (V := Box) volume hBox
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  have hj (f : 𝓓(V, ℝ)) : (j f : Fixed(a) → ℝ) = f := by simp [j, hVU]
  intro f hf
  let g₀ := localScalarMultiplierCLM hδ (j f)
  have hg₀ : tsupport g₀ ⊆ tsupport f :=
    (tsupport_mul_subset_left : tsupport g₀ ⊆ tsupport (j f)).trans (by rw [hj])
  let g := productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) g₀
  have hg (z : Fixed(a)) (t : Fin d → ℝ) : g (z, t) = χ t * g₀ z := by
    rw [productKernelTestCLM_apply]
    rfl
  have hgJ (p : Params(a)) : J g p = g (p.2, k.symm p.1) := by
    have h := hJ g p.2 (k.symm p.1)
    change J g (k (k.symm p.1), p.2) = _ at h
    rwa [k.apply_symm_apply] at h
  have hsupp : tsupport (J g) ⊆ Prod.snd ⁻¹' tsupport g₀ := by
    refine closure_minimal ?_ ((isClosed_tsupport g₀).preimage continuous_snd)
    intro p hp
    by_contra hn
    apply hp
    rw [hgJ p, hg, image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hInt : productFiberIntegralTest volume g = g₀ := by
    ext z
    rw [productFiberIntegralTest_apply]
    simp_rw [hg z]
    rw [integral_mul_const, hχ, one_mul]
  have hJreg (p : Params(a)) (hp : p ∈ tsupport (J g)) : IsHarishChandraRegular I (slice(a) p.2) := by
    obtain ⟨hl, hr'⟩ := hf (hg₀ (hsupp hp))
    exact (show IsHarishChandraRegular I (slice(a) p.2) ↔ p.2 ∈ Regular(a) from hl).mpr hr'
  have h := (hS g).symm.trans (normalized_regular_integral I hclass μ a e₀ hx e.contMDiffOn_invFun
    hφ L hD hρ hpos hΘ σ c hμ (J g) hJreg)
  rw [hInt] at h
  have hm : StronglyMeasurable (fun p : Params(a) => (J g p : ℂ) * Θ (slice(a) p.2)) :=
    ((Complex.continuous_ofReal.comp (J g).continuous).measurable.mul
      ((measurable_regular_haar I μ hΘ).comp
        ((contMDiff_translatedCentralizerExponential I a).continuous.comp continuous_snd).measurable)).stronglyMeasurable
  change S g₀ = _
  rw [h, hσK, integral_map_of_stronglyMeasurable K.continuous.measurable hm, Complex.real_smul]
  have hχ' : (∫ t, (χ t : ℂ)) = 1 := by rw [integral_complex_ofReal, hχ, Complex.ofReal_one]
  let b (z : Fixed(a)) := (g₀ z : ℂ) * Θ (slice(a) z)
  have he (q : Fixed(a) × (Fin d → ℝ)) :
      (J g (K q) : ℂ) * Θ (slice(a) (K q).2) = b q.1 * (χ q.2 : ℂ) := by
    change (J g (k q.2, q.1) : ℂ) * Θ (slice(a) q.1) = _
    rw [hJ, hg, Complex.ofReal_mul]
    unfold b
    ring
  simp_rw [he]
  rw [integral_prod_mul b (fun t => (χ t : ℂ)), hχ', mul_one, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (f : Fixed(a) → ℝ)
  · have hz' : z ∈ (show Set Fixed(a) from Regular(a)) := (hf hz).2
    dsimp only
    rw [fixedSliceRegularDensity, indicator_of_mem hz']
    simp only [b, g₀, localScalarMultiplierCLM_apply, hj, Complex.ofReal_mul, δ]
    ring
  · simp only [b, image_eq_zero_of_notMem_tsupport (mt (@hg₀ z) hz),
      image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul, mul_zero]

end Langlands.Archimedean
