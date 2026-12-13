import Langlands.Representation.Archimedean.HarishChandraExponentialSliceRepresentative
import Batteries.Tactic.OpenPrivate

/-! # Removing the half-density from a represented slice -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.HarmonicAnalysis

open private locallyIntegrableOn_continuousOn_mul from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceRepresentative

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

/-- Local representation by a measurable integrable density on an
open neighborhood of the point inside the test domain. -/
def HasLocallyIntegrableRealTestDensityNear {U : Opens X} (ν : Measure X)
    (S : 𝓓'(U, ℂ)) (x : X) : Prop :=
  ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ∃ v : X → ℂ, IsLocallyIntegrableRealTestDensity ν S W v

variable [BorelSpace X] [FiniteDimensional ℝ X] {ν : Measure X}
  {U V W : Opens X} {S : 𝓓'(U, ℂ)} {δ : X → ℝ}

/-- Divide the density by a nonzero smooth test multiplier and view
the result as a density for the original distribution. -/
theorem IsLocallyIntegrableRealTestDensity.of_restrictOpen_mul
    (hδ : ContDiffOn ℝ ∞ δ U) (hδm : Measurable δ) (hδne : ∀ x ∈ U, δ x ≠ 0)
    (hVU : V ≤ U) (hWV : W ≤ V) {v : X → ℂ}
    (hv : IsLocallyIntegrableRealTestDensity ν
      (restrictOpenDistribution hVU (S.comp (localScalarMultiplierCLM hδ))) W v) :
    IsLocallyIntegrableRealTestDensity ν S W (fun x => ((δ x)⁻¹ : ℝ) • v x) := by
  let c (x : X) : ℂ := ((δ x)⁻¹ : ℝ)
  have hWU := hWV.trans hVU
  have hinv := (hδ.mono hWU).inv fun x hx => hδne x (hWU hx)
  have hc : ContinuousOn c W := Complex.continuous_ofReal.comp_continuousOn hinv.continuousOn
  have hcm : Measurable c := Complex.measurable_ofReal.comp hδm.inv
  refine ⟨hcm.mul hv.1, locallyIntegrableOn_continuousOn_mul hv.2.1 hc, fun f hf => ?_⟩
  let f₀ : 𝓓(W, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
  let j : 𝓓(W, ℝ) →L[ℝ] 𝓓(V, ℝ) := TestFunction.monoCLM ℝ
  let i : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  let g₀ := localScalarMultiplierCLM hinv f₀
  let g := j g₀
  have hg : (g : X → ℝ) = g₀ := by simp [g, j, hWV]
  have hi : (i g : X → ℝ) = g := by simp [i, hVU]
  have hgs : tsupport g ⊆ W := by rw [hg]; exact g₀.tsupport_subset
  have hgv (x : X) : g x = f x * (δ x)⁻¹ := (congrFun hg x).trans rfl
  have htest : localScalarMultiplierCLM hδ (i g) = f := by
    ext x
    rw [localScalarMultiplierCLM_apply, congrFun hi x, hgv]
    by_cases hx : x ∈ W
    · rw [mul_assoc, inv_mul_cancel₀ (hδne x (hWU hx)), mul_one]
    · have hfx : f x = 0 := f₀.zero_on_compl hx
      rw [hfx, zero_mul, zero_mul]
  have h := hv.2.2 g hgs
  change S (localScalarMultiplierCLM hδ (i g)) = _ at h
  rw [htest] at h
  simpa only [hgv, Complex.ofReal_mul, mul_assoc, Complex.real_smul] using h

theorem HasLocallyIntegrableRealTestDensityNear.of_restrictOpen_mul
    (hδ : ContDiffOn ℝ ∞ δ U) (hδm : Measurable δ) (hδne : ∀ x ∈ U, δ x ≠ 0)
    (hVU : V ≤ U) {x : X}
    (h : HasLocallyIntegrableRealTestDensityNear ν
      (restrictOpenDistribution hVU (S.comp (localScalarMultiplierCLM hδ))) x) :
    HasLocallyIntegrableRealTestDensityNear ν S x := by
  obtain ⟨W, hWV, hx, v, hv⟩ := h
  exact ⟨W, hWV.trans hVU, hx, _,
    IsLocallyIntegrableRealTestDensity.of_restrictOpen_mul hδ hδm hδne hVU hWV hv⟩

end Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

open private sliceDensity from Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev halfDensityFixedModule (a : G) : Submodule ℝ E :=
  (realAdjointFixedSubalgebra I a).toSubmodule

local notation "Fixed(" a ")" => halfDensityFixedModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

set_option maxHeartbeats 850000 in
/-- The unweighted slice factor has a density near zero whenever the
restricted half-density-weighted factor has one. -/
theorem HasLocallyIntegrableRealTestDensityNear.of_exponentialSliceSquareRootDistribution
    (a : G) (L : Params(a) ≃L[ℝ] E) {U V : Opens Fixed(a)} (hVU : V ≤ U)
    (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hpos : ∀ z ∈ U, 0 < sliceDensity I a L z) {ν : Measure Fixed(a)} {S : 𝓓'(U, ℂ)}
    (h : HasLocallyIntegrableRealTestDensityNear ν
      (restrictOpenDistribution hVU (exponentialSliceSquareRootDistribution I a L hσ hpos S)) 0) :
    HasLocallyIntegrableRealTestDensityNear ν S 0 := by
  let δ := fixedExponentialSliceHalfDensity I a L
  have hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hpos z hz).ne'
  have hδne (z : Fixed(a)) (hz : z ∈ U) : δ z ≠ 0 := (Real.sqrt_pos.2 (hpos z hz)).ne'
  have hρ : Continuous (fixedExponentialSliceDensity I a L) :=
    (contDiff_continuousLinearMap_det.comp (contDiff_const.clm_comp
      (contDiff_rightCoordinateDerivative I (contMDiff_fixedExponentialConjugationSlice I a)))).continuous.abs
  have hδm : Measurable δ :=
    (Real.continuous_sqrt.comp (hρ.comp (continuous_const.prodMk continuous_id))).measurable
  exact HasLocallyIntegrableRealTestDensityNear.of_restrictOpen_mul hδ hδm hδne hVU h

end Langlands.Archimedean
