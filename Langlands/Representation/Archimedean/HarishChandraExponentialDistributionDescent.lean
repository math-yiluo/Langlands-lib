import Langlands.Representation.Archimedean.ConjugationInvariantCoordinateDensity
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceRegularity
import Langlands.Representation.Archimedean.HarishChandraUnimodular
import Langlands.Representation.Archimedean.NormalizedConjugationSlice

/-! # Distribution descent in translated exponential coordinates -/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

@[simp]
theorem fixedExponentialConjugationSlice_zero (a : G) :
    fixedExponentialConjugationSlice I a 0 = a := by
  change boundarylessExponential I 0 * (a * boundarylessExponential I 0) *
    (boundarylessExponential I 0)⁻¹ = a
  simp

theorem contMDiff_fixedExponentialConjugationSlice (a : G) :
    ContMDiff 𝓘(ℝ, Params(a)) I ∞ (fixedExponentialConjugationSlice I a) := by
  let F : Params(a) →L[ℝ] E := (Orbit(a)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let K : Params(a) →L[ℝ] E := (Fixed(a)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hF := (contMDiff_boundarylessExponential (G := G) I).comp F.contDiff.contMDiff
  have hK := (contMDiff_boundarylessExponential (G := G) I).comp K.contDiff.contMDiff
  exact (hF.mul (contMDiff_const.mul hK)).mul hF.inv

/-- In a split exponential conjugation chart, the coordinate density stays
    defined across the singular points of the slice. -/
def fixedExponentialSliceDensity (a : G) (L : Params(a) ≃L[ℝ] E) : Params(a) → ℝ :=
  rightCoordinateDensity I L (fixedExponentialConjugationSlice I a)

/-- Restrict the exponential chart to the domain of the ordinary chart at its base. -/
theorem exists_fixedExponentialConjugationPartialDiffeomorph (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, Params(a)) I Params(a) G ∞,
      0 ∈ e.source ∧ e.target ⊆ (extChartAt I a).source ∧
      EqOn (fixedExponentialConjugationSlice I a) e e.source := by
  obtain ⟨e, h₀, he⟩ := isLocalDiffeomorphAt_fixedExponentialConjugationSlice I a ha
  let V := (extChartAt I a).source
  let e' := (e.toOpenPartialHomeomorph.symm.restrOpen V (isOpen_extChartAt_source a)).symm
  have hsource : e'.source ⊆ e.source := fun _ h => h.1
  have htarget : e'.target ⊆ e.target := inter_subset_left
  have hbase : e (0 : Params(a)) = a :=
    (he h₀).symm.trans (fixedExponentialConjugationSlice_zero I a)
  have haV : a ∈ V := mem_extChartAt_source a
  have h₀' : (0 : Params(a)) ∈ e'.source := by
    change (0 : Params(a)) ∈ e.source ∧ e (0 : Params(a)) ∈ V
    exact ⟨h₀, hbase.symm ▸ haV⟩
  refine ⟨{ toPartialEquiv := e'.toPartialEquiv
            open_source := e'.open_source
            open_target := e'.open_target
            contMDiffOn_toFun := e.contMDiffOn_toFun.mono hsource
            contMDiffOn_invFun := e.contMDiffOn_invFun.mono htarget },
    h₀', inter_subset_right, fun _ hp => he (hsource hp)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] in
private theorem exists_productBox_in_domain {O Z : Type*}
    [NormedAddCommGroup O] [NormedSpace ℝ O] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {d : ℕ} (k : (Fin d → ℝ) ≃L[ℝ] O) (Ω : Opens (O × Z)) (h₀ : (0 : O × Z) ∈ Ω) :
    ∃ r > (0 : ℝ), ∃ (Q : Opens O) (U : Opens Z), 0 ∈ U ∧
      k ⁻¹' (Q : Set O) = openIntervalBox d (-r) r ∧ productTestDomain Q U ≤ Ω := by
  let φ : (Fin d → ℝ) × Z → O × Z := fun p => (k p.1, p.2)
  have hφ : Continuous φ := (k.continuous.comp continuous_fst).prodMk continuous_snd
  have hV : IsOpen (φ ⁻¹' (Ω : Set (O × Z))) := Ω.isOpen.preimage hφ
  have hV₀ : ((0 : Fin d → ℝ), (0 : Z)) ∈ φ ⁻¹' (Ω : Set (O × Z)) := by
    simpa [φ, ← Prod.zero_eq_mk] using h₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV _ hV₀
  let B := openIntervalBox d (-r) r
  let Q : Opens O := ⟨k.symm ⁻¹' (B : Set (Fin d → ℝ)), B.isOpen.preimage k.symm.continuous⟩
  let U : Opens Z := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  refine ⟨r, hr, Q, U, Metric.mem_ball_self hr, ?_, ?_⟩
  · ext t
    simp [Q, B]
  · intro p hp
    have hp' := mem_productTestDomain.mp hp
    have ht : k.symm p.1 ∈ B := hp'.1
    have hnorm : k.symm p.1 ∈ Metric.ball 0 r := by
      rw [ball_pi _ hr]
      intro i _
      simpa only [Metric.mem_ball, Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using
        mem_openIntervalBox.mp ht i
    have h := hball (show (k.symm p.1, p.2) ∈ Metric.ball (0, 0) r by
      rw [← ball_prod_same]
      exact ⟨hnorm, hp'.2⟩)
    simpa [φ] using h

set_option maxHeartbeats 1600000 in
/-- In a neighbourhood of a split element, division by the coordinate density
    lets a conjugation-invariant distribution factor through integration in the
    orbit parameter and a distribution on the fixed Lie algebra. -/
theorem exists_normalizedExponentialConjugationFactor
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hclass : IsHarishChandraClass (G := G) I)
    (a : G) (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}
    (hD : IsConjugationInvariantDistribution I D) :
    let d := Module.finrank ℝ Orbit(a)
    let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, Params(a)) I Params(a) G ∞)
      (L : Params(a) ≃L[ℝ] E) (r : ℝ) (U : Opens Fixed(a)),
      let Ω := localCoordinateDomain I a e.toOpenPartialHomeomorph
      let ρ := fixedExponentialSliceDensity I a L
      0 ∈ e.source ∧ e.target ⊆ (extChartAt I a).source ∧
      EqOn (fixedExponentialConjugationSlice I a) e e.source ∧ 0 < r ∧ 0 ∈ U ∧
      ∃ (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ p ∈ Ω, 0 < ρ p)
        (J : 𝓓(productTestDomain U (openIntervalBox d (-r) r), ℝ) →L[ℝ] 𝓓(Ω, ℝ))
        (S : 𝓓'(U, ℂ)),
        (∀ f z t, J f (k t, z) = f (z, t)) ∧
        ∀ f, normalizedConjugationCoordinateDistribution I a e.toOpenPartialHomeomorph
          e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f) := by
  dsimp only
  obtain ⟨e, h₀, htarget, he⟩ := exists_fixedExponentialConjugationPartialDiffeomorph I a ha
  obtain ⟨L₀, _⟩ :=
    (isLocalDiffeomorphAt_fixedExponentialConjugationSlice I a ha).isInvertible_mfderiv (by simp)
  let L : Params(a) ≃L[ℝ] E := L₀
  let φ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I a φ
  have hΩ : (Ω : Set Params(a)) = φ.source := coe_localCoordinateDomain_eq_source I a φ htarget
  have hΩmem {p : Params(a)} : p ∈ Ω ↔ p ∈ φ.source := Set.ext_iff.mp hΩ p
  let d := Module.finrank ℝ Orbit(a)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  obtain ⟨r, hr, Q, U, hUz, hQ, hU⟩ := exists_productBox_in_domain k Ω (hΩmem.mpr h₀)
  let ρ := fixedExponentialSliceDensity I a L
  have hsmooth := contMDiff_fixedExponentialConjugationSlice I a
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I φ
    e.contMDiffOn_toFun e.contMDiffOn_invFun he
  have hρ : ContDiffOn ℝ ∞ ρ Ω := by
    change ContDiffOn ℝ ∞ (rightCoordinateDensity I L (fixedExponentialConjugationSlice I a)) Ω
    rw [hΩ]
    exact contDiffOn_rightCoordinateDensity I L hsmooth hloc
  have hpos (p : Params(a)) (hp : p ∈ Ω) : 0 < ρ p :=
    rightCoordinateDensity_pos I L (hloc ⟨p, hΩmem.mp hp⟩)
  have hdiv (X : GroupLieAlgebra I G) :
      HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I φ X) := by
    have h := hasZeroWeightedDivergence_rightCoordinateDensity I φ e.contMDiffOn_toFun
      e.contMDiffOn_invFun hsmooth he L (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass) X
    intro p hp
    exact h p (hΩmem.mp hp)
  let A (x : Orbit(a)) := boundarylessExponential (G := G) I (x : E)
  let B (y : Fixed(a)) := translatedCentralizerExponential I a y
  have hA : ContMDiff 𝓘(ℝ, Orbit(a)) I ∞ A :=
    (contMDiff_boundarylessExponential (G := G) I).comp (Orbit(a)).subtypeL.contDiff.contMDiff
  have hφ : EqOn φ (fun p : Params(a) => A p.1 * B p.2 * (A p.1)⁻¹) φ.source := he.symm
  have hrr : -r < r := by linarith
  obtain ⟨J, S, hJ, hS⟩ := exists_normalizedConjugationSliceFactor I a φ
    e.contMDiffOn_toFun e.contMDiffOn_invFun htarget hD hρ hpos hdiv A hA B hφ k hrr hQ U hU
  exact ⟨e, L, r, U, h₀, htarget, he, hr, hUz, hρ, hpos, J, S, hJ, hS⟩

end Langlands.Archimedean
