import Langlands.Analysis.ManifoldTestCoordinatePullback
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceEigen
import Langlands.Representation.Archimedean.HarishChandraFixedEigenUniqueness
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function LieAlgebra MeasureTheory Module NormedSpace Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.Geometry.Manifold
open Langlands.HarmonicAnalysis

open private contDiffOn_inv_density from Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization
open private restrictOpen_isInvariantUnderLinearFields from
  Langlands.Representation.Archimedean.RealAdjointCentralizerPolynomialDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Test" => ManifoldTestFunction I G

/-- Vanishing of a distribution on all manifold tests supported in a set. -/
def ManifoldDistributionIsVanishingOn (D : Test →ₗ[ℂ] ℂ) (s : Set G) : Prop :=
  ∀ f : Test, tsupport (f : G → ℂ) ⊆ s → D f = 0

section NormalizedSupport

variable {O Z : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (a : G) (e : OpenPartialHomeomorph (O × Z) G)
  (hx : e.target ⊆ (extChartAt I a).source)
  (he : ContMDiffOn 𝓘(ℝ, O × Z) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, O × Z) ∞ e.symm e.target)
  {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D)

local notation "Ω" => localCoordinateDomain I a e

variable {ρ : O × Z → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (localCoordinateDomain I a e))
  (hpos : ∀ p ∈ localCoordinateDomain I a e, 0 < ρ p)

set_option maxHeartbeats 600000 in
omit [FiniteDimensional ℝ E] in
include hx in
private theorem isVanishingOn_normalizedConjugationCoordinateDistribution
    {s : Set G} {t : Set (O × Z)} (hvan : ManifoldDistributionIsVanishingOn I D s)
    (hmap : e '' (t ∩ (Ω : Set (O × Z))) ⊆ s) :
    Distribution.IsVanishingOn (normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos) t := by
  intro f hf
  let g := localScalarMultiplierCLM (contDiffOn_inv_density hρ hpos) f
  change D (ofRealLocalCoordinates I a e hs g) = 0
  apply hvan
  have hg : tsupport (g : O × Z → ℝ) ⊆ tsupport (f : O × Z → ℝ) := tsupport_mul_subset_left
  exact (tsupport_ofRealLocalCoordinates_subset I a e hx hs g).trans
    ((image_mono (subset_inter (hg.trans hf) g.tsupport_subset)).trans hmap)

set_option maxHeartbeats 850000 in
omit [FiniteDimensional ℝ E] in
include hx he in
private theorem isVanishingOn_of_normalizedConjugationCoordinateDistribution
    {t : Set (O × Z)}
    (hvan : Distribution.IsVanishingOn (normalizedConjugationCoordinateDistribution I a e hs hD hρ hpos) t) :
    ManifoldDistributionIsVanishingOn I D (e '' (t ∩ (Ω : Set (O × Z)))) := by
  let T := hD.1.localCoordinatesCLM I a e hs
  let R := complexDistributionRealTests T
  have hR : Distribution.IsVanishingOn R t := by
    intro f hf
    let g := localScalarMultiplierCLM hρ f
    have hg : tsupport (g : O × Z → ℝ) ⊆ tsupport (f : O × Z → ℝ) := tsupport_mul_subset_left
    exact (localDensityNormalizedDistribution_eval_mul hρ hpos R f).symm.trans (hvan g (hg.trans hf))
  have hT := (isVanishingOn_complexDistributionRealTests_iff T t).mp hR
  intro f hf
  have hΩ : (Ω : Set (O × Z)) = e.source := coe_localCoordinateDomain_eq_source I a e hx
  have hft : tsupport (f : G → ℂ) ⊆ e.target := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hf hy
    exact e.map_source (hΩ ▸ hp.2)
  let g := localCoordinatesPullback I a e hx he f hft
  have hg : tsupport (g : O × Z → ℂ) ⊆ t := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := tsupport_localCoordinatesPullback I a e hx he f hft hp
    obtain ⟨q, hq, rfl⟩ := hf hy
    rw [e.left_inv (hΩ ▸ hq.2)]
    exact hq.1
  have hz : D (ofLocalCoordinates I a e hs g) = 0 := hT g hg
  rwa [ofLocalCoordinates_localCoordinatesPullback I a e hx he hs] at hz

end NormalizedSupport

local notation "F(" a ")" => realAdjointFixedSubalgebra I a
private abbrev factorFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => factorFixedModule I a
local notation "Dg(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (Dg(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- A conjugation-invariant distribution satisfying the group Casimir
    eigen-equation. -/
def IsHarishChandraCasimirEigenDistribution (hclass : IsHarishChandraClass (G := G) I)
    (D : Test →ₗ[ℂ] ℂ) (eigenvalue : ℂ) : Prop :=
  IsConjugationInvariantDistribution I D ∧
    ∀ f, D (leftCasimirTestAction I hclass f) = eigenvalue * D f

omit [I.Boundaryless] [T2Space G] in
private theorem restrictOpen_quadraticEigen
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    {ha : IsCompl Orbit(a) (LinearMap.ker (Dg(a)))}
    {U V : Opens Fixed(a)} (hVU : V ≤ U) {T : 𝓓'(U, ℂ)} {eigenvalue : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T eigenvalue) :
    IsExponentialSliceQuadraticEigenDistribution I hclass a ha
      (restrictOpenDistribution hVU T) eigenvalue := by
  refine ⟨restrictOpen_isInvariantUnderLinearFields hVU hT.1, ?_⟩
  have h := restrictOpenDistribution_bilinFormLaplacianDistributionAction
    (E := Fixed(a)) hVU (harishChandraFixedInvariantForm I hclass a)
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) (finBasis ℝ Fixed(a)) T
  exact h.symm.trans (congrArg (restrictOpenDistribution hVU) hT.2)

private theorem restrictOpenDistribution_trans
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (T : 𝓓'(U, ℂ)) :
    restrictOpenDistribution hWV (restrictOpenDistribution hVU T) =
      restrictOpenDistribution (hWV.trans hVU) T := by
  apply DFunLike.ext
  intro f
  change T (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ f : 𝓓(V, ℝ))) =
    T (TestFunction.monoCLM ℝ f)
  congr 1
  ext x
  simp [hWV, hVU, hWV.trans hVU]

private theorem tsupport_productFiberIntegralTest_subset_fst
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {U : Opens X} {V : Opens Y} (f : 𝓓(productTestDomain U V, ℝ)) :
    tsupport (productFiberIntegralTest μ f) ⊆ Prod.fst '' tsupport f := by
  refine closure_minimal ?_ (f.hasCompactSupport.image continuous_fst).isClosed
  intro x hx
  by_contra hn
  apply hx
  rw [productFiberIntegralTest_apply]
  have hz (y : Y) : f (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x, y), h, rfl⟩)
  simp [hz]

open private sliceDensity from Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 6000000 in
/-- Vanishing on the regular set forces a conjugation-invariant Casimir
    eigen-distribution to vanish near each element with a split adjoint map at one. -/
theorem IsHarishChandraCasimirEigenDistribution.exists_isVanishingOn_of_isCompl
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (Dg(a))))
    {D : Test →ₗ[ℂ] ℂ} {eigenvalue : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution I hclass D eigenvalue)
    (hreg : ManifoldDistributionIsVanishingOn I D {g | IsHarishChandraRegular I g}) :
    ∃ U : Opens G, a ∈ U ∧ ManifoldDistributionIsVanishingOn I D U := by
  let d := Module.finrank ℝ Orbit(a)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨e, L, r, U, hzero, hx, hφ, hr, hU, hρ, hpos, hσ, hσpos, J, S, hJ, hS, heigen⟩ :=
    exists_normalizedExponentialSlice_radialCasimir_eigen I hclass a ha hD.1 eigenvalue hD.2
  let e₀ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I a e₀
  let C := normalizedConjugationCoordinateDistribution I a e₀ e.contMDiffOn_invFun hD.1 hρ hpos
  let Box := openIntervalBox d (-r) r
  let Q : Opens Orbit(a) := ⟨k.symm ⁻¹' (Box : Set (Fin d → ℝ)),
    Box.isOpen.preimage k.symm.continuous⟩
  have hBox : (0 : Fin d → ℝ) ∈ Box :=
    mem_openIntervalBox.mpr (fun _ => ⟨neg_lt_zero.mpr hr, hr⟩)
  have hQ : (0 : Orbit(a)) ∈ Q := by
    change k.symm 0 ∈ Box
    simpa only [map_zero] using hBox
  have hΩ : (Ω : Set Params(a)) = e₀.source := coe_localCoordinateDomain_eq_source I a e₀ hx
  have hSinv := isInvariantUnderLinearFields_normalizedExponentialSliceFactor
    I hclass a ha e hx hφ L hD.1 hρ hpos k (by linarith : -r < r) hJ hS
  let δ := fixedExponentialSliceHalfDensity I a L
  have hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hσpos z hz).ne'
  let R := exponentialSliceSquareRootDistribution I a L hσ hσpos S
  obtain ⟨V, hVU, hV, hT⟩ :=
    exists_exponentialSliceSquareRootDistribution_quadratic_eigen
      I hclass a μ ha L hU hσ hσpos S hSinv eigenvalue heigen
  have hloc : {z : Fixed(a) | IsHarishChandraRegular I (translatedCentralizerExponential I a z) ↔
      LieAlgebra.IsRegular ℝ (show F(a) from z)} ∈ 𝓝 (0 : Fixed(a)) :=
    eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
      I hclass μ a ha
  obtain ⟨s, hs, hsreg⟩ := Metric.mem_nhds_iff.mp hloc
  let W : Opens Fixed(a) := V ⊓ ⟨Metric.ball 0 s, Metric.isOpen_ball⟩
  have hW : (0 : Fixed(a)) ∈ W := ⟨hV, Metric.mem_ball_self hs⟩
  have hWV : W ≤ V := inf_le_left
  have hWU := hWV.trans hVU
  have hWreg (z : Fixed(a)) (hz : z ∈ W) :
      IsHarishChandraRegular I (translatedCentralizerExponential I a z) ↔
        LieAlgebra.IsRegular ℝ (show F(a) from z) := hsreg hz.2
  have hTW := restrictOpen_quadraticEigen I hclass a hWV hT
  change IsExponentialSliceQuadraticEigenDistribution I hclass a ha
    (restrictOpenDistribution hWV (restrictOpenDistribution hVU R)) _ at hTW
  rw [restrictOpenDistribution_trans] at hTW
  let j : 𝓓(W, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  have hj (f : 𝓓(W, ℝ)) : (j f : Fixed(a) → ℝ) = f := by simp [j, hWU]
  let reg := {z : Fixed(a) | LieAlgebra.IsRegular ℝ (show F(a) from z)}
  let reg' := {p : Params(a) | IsHarishChandraRegular I (e₀ p)}
  have hC : Distribution.IsVanishingOn C reg' :=
    isVanishingOn_normalizedConjugationCoordinateDistribution
      I a e₀ hx e.contMDiffOn_invFun hD.1 hρ hpos hreg (by
        rintro _ ⟨p, hp, rfl⟩
        exact hp.1)
  have hCreg (p : Params(a)) (hp : p ∈ Ω) (hW₂ : p.2 ∈ W) (hreg₂ : p.2 ∈ reg) :
      p ∈ reg' := by
    have h := (hWreg p.2 hW₂).mpr hreg₂
    have hp' : p ∈ e.source := by
      change p ∈ (Ω : Set Params(a)) at hp
      exact hΩ ▸ hp
    change IsHarishChandraRegular I (e p)
    rw [← hφ hp', IsHarishChandraRegular, fixedExponentialConjugationSlice,
      adjointGeneralizedFixedDimension_conjugation]
    exact h
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest (V := Box) volume hBox
  have hTreg : Distribution.IsVanishingOn (restrictOpenDistribution hWU R) reg := by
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
    have hJreg : tsupport (J g) ⊆ reg' := fun p hp =>
      hCreg p ((J g).tsupport_subset hp) (f.tsupport_subset (hg₀ (hsupp hp))) (hf (hg₀ (hsupp hp)))
    have hInt : productFiberIntegralTest volume g = g₀ := by
      ext z
      rw [productFiberIntegralTest_apply]
      simp_rw [hg z]
      rw [integral_mul_const, hχ, one_mul]
    have h := (hS g).symm.trans (hC (J g) hJreg)
    change S (productFiberIntegralTest volume g) = 0 at h
    change S g₀ = 0
    rwa [hInt] at h
  have hTzero := IsExponentialSliceQuadraticEigenDistribution.eq_zero_of_vanishingOn_regular
    I hclass hTW hTreg
  have hδne (z : Fixed(a)) (hz : z ∈ W) : δ z ≠ 0 :=
    (Real.sqrt_pos.2 (hσpos z (hWU hz))).ne'
  have hInv := (hδ.mono hWU).inv hδne
  have hSzero : Distribution.IsVanishingOn S W := by
    intro f hf
    let f₀ : 𝓓(W, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
    let g := localScalarMultiplierCLM hInv f₀
    have h : S (localScalarMultiplierCLM hδ (j g)) = 0 := DFunLike.congr_fun hTzero g
    have hfg : localScalarMultiplierCLM hδ (j g) = f := by
      ext z
      rw [localScalarMultiplierCLM_apply, congrFun (hj g) z, localScalarMultiplierCLM_apply]
      change (f z * (δ z)⁻¹) * δ z = f z
      by_cases hz : z ∈ W
      · rw [mul_assoc, inv_mul_cancel₀ (hδne z hz), mul_one]
      · have hz' : f z = 0 := f₀.zero_on_compl hz
        rw [hz', zero_mul, zero_mul]
    rwa [hfg] at h
  let P := productTestDomain Q W
  have hCP : Distribution.IsVanishingOn C P := by
    intro f hf
    let K :=
      (ContinuousLinearEquiv.prodComm ℝ Fixed(a) (Fin d → ℝ)).trans
        (k.prodCongr (ContinuousLinearEquiv.refl ℝ Fixed(a)))
    have hK : K ⁻¹' (P : Set Params(a)) =
        (productTestDomain W Box : Set (Fixed(a) × (Fin d → ℝ))) := by
      ext p
      change (k.symm (k p.2) ∈ Box ∧ p.1 ∈ W) ↔ (p.1 ∈ W ∧ p.2 ∈ Box)
      rw [k.symm_apply_apply, and_comm]
    let f₀ : 𝓓(P, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
    let g₀ := openLinearTestPullbackCLM K hK f₀
    have hWB : productTestDomain W Box ≤ productTestDomain U Box :=
      fun _ hp => ⟨hWU hp.1, hp.2⟩
    let g : 𝓓(productTestDomain U Box, ℝ) := TestFunction.monoCLM ℝ g₀
    have hg : (g : Fixed(a) × (Fin d → ℝ) → ℝ) = g₀ := by simp [g, hWB]
    have hJg : J g = f := by
      ext p
      have h := hJ g p.2 (k.symm p.1)
      change J g (k (k.symm p.1), p.2) = _ at h
      rw [k.apply_symm_apply] at h
      change J g (p.1, p.2) = f p
      rw [h, hg, openLinearTestPullbackCLM_apply]
      change f (k (k.symm p.1), p.2) = f p
      rw [k.apply_symm_apply]
    have hSg : S (productFiberIntegralTest volume g) = 0 := by
      apply hSzero
      refine (tsupport_productFiberIntegralTest_subset_fst g).trans ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (g₀.tsupport_subset (hg ▸ hp)).1
    have h := (hS g).trans hSg
    change C (J g) = 0 at h
    rwa [hJg] at h
  refine ⟨⟨e₀ '' ((P : Set Params(a)) ∩ Ω), e₀.isOpen_image_of_subset_source
    (P.isOpen.inter Ω.isOpen) (fun _ hp => hΩ ▸ hp.2)⟩, ?_, ?_⟩
  · refine ⟨0, ⟨⟨hQ, hW⟩, hΩ.symm ▸ hzero⟩, ?_⟩
    change e 0 = a
    rw [← hφ hzero]
    change boundarylessExponential I 0 * (a * boundarylessExponential I 0) *
      (boundarylessExponential I 0)⁻¹ = a
    simp [boundarylessExponential_zero]
  · exact isVanishingOn_of_normalizedConjugationCoordinateDistribution
      I a e₀ hx e.contMDiffOn_toFun e.contMDiffOn_invFun hD.1 hρ hpos hCP

end Langlands.Archimedean
