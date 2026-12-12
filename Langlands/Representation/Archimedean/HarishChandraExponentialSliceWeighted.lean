import Langlands.HarmonicAnalysis.Distribution.BilinFormDensityRadialTest
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceInvariance

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

variable [I.Boundaryless] [T2Space G]

private def sliceDensity (a : G) (L : Params(a) ≃L[ℝ] E) (z : Fixed(a)) : ℝ :=
  fixedExponentialSliceDensity (E := E) (G := G) I a L ((0 : Orbit(a)), z)

/-- The square root of the chart density at zero orbit parameter. -/
def fixedExponentialSliceHalfDensity (a : G) (L : Params(a) ≃L[ℝ] E) (z : Fixed(a)) : ℝ :=
  Real.sqrt (sliceDensity I a L z)

/-- Multiply the density-normalized slice distribution by the positive
    square root of the slice density. -/
def exponentialSliceSquareRootDistribution (a : G) (L : Params(a) ≃L[ℝ] E)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hpos : ∀ (z : Fixed(a)), z ∈ U → 0 < sliceDensity I a L z)
    (S : 𝓓'(U, ℂ)) : 𝓓'(U, ℂ) :=
  S.comp (localScalarMultiplierCLM (hσ.sqrt fun z hz => (hpos z hz).ne'))

/-- The square-root normalization preserves infinitesimal adjoint invariance. -/
theorem isInvariantUnderLinearFields_exponentialSliceSquareRootDistribution
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (L : Params(a) ≃L[ℝ] E)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hpos : ∀ (z : Fixed(a)), z ∈ U → 0 < sliceDensity I a L z)
    {S : 𝓓'(U, ℂ)} (hS : IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I a ha) S) :
    IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I a ha)
      (exponentialSliceSquareRootDistribution I a L hσ hpos S) := by
  intro X
  apply ContinuousLinearMap.ext
  intro f
  let W := exponentialSliceFixedAdjointField I a ha X
  let hW : ContDiffOn ℝ ∞ W U := W.contDiff.contDiffOn
  let σ := sliceDensity I a L
  let δ := fixedExponentialSliceHalfDensity I a L
  let hδ : ContDiffOn ℝ ∞ δ U := hσ.sqrt fun z hz => (hpos z hz).ne'
  let m := localScalarMultiplierCLM hδ
  have hcomm : m (vectorFieldDivergenceTest hW f) = vectorFieldDivergenceTest hW (m f) := by
    ext z
    by_cases hz : z ∈ U
    · have hσz := ((hσ.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hσW := fderiv_fixedExponentialSliceDensity_zero_fst_apply_adjoint I hclass a ha L X z
        hσz.differentiableAt
      have hδz := (Real.hasStrictDerivAt_sqrt (hpos z hz).ne').hasDerivAt.comp_hasFDerivAt z hσz
      have hδW : fderiv ℝ δ z (W z) = 0 := by
        have hδder := hδz.fderiv
        change fderiv ℝ δ z = _ at hδder
        rw [hδder]
        change (1 / (2 * δ z)) * fderiv ℝ σ z (W z) = 0
        change fderiv ℝ σ z (W z) = 0 at hσW
        rw [hσW, mul_zero]
      have hcoe : (m f : Fixed(a) → ℝ) = fun w => f w * δ w :=
        funext (localScalarMultiplierCLM_apply hδ f)
      have hd := ((hδ.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hmul := ((f.contDiff.differentiable (by simp) z).hasFDerivAt.mul hd).fderiv
      change fderiv ℝ (fun w => f w * δ w) z = _ at hmul
      rw [show m (vectorFieldDivergenceTest hW f) z = vectorFieldDivergenceTest hW f z * δ z from
        localScalarMultiplierCLM_apply hδ _ _, vectorFieldDivergenceTest_apply, vectorFieldDivergenceTest_apply,
        show m f z = f z * δ z from localScalarMultiplierCLM_apply hδ _ _, hcoe, hmul]
      simp only [add_apply, smul_apply, smul_eq_mul, hδW, mul_zero]
      ring
    · rw [TestFunction.zero_on_compl _ hz, TestFunction.zero_on_compl _ hz]
  change S (m (vectorFieldDivergenceTest hW f)) = 0
  rw [hcomm]
  exact DFunLike.congr_fun (hS X) (m f)

/-- The square-root weighted slice distribution satisfies the eigen-equation
    for the constant-coefficient quadratic minus the density potential. -/
theorem eval_exponentialSliceSquareRootDistribution_quadratic_sub_potential
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (L : Params(a) ≃L[ℝ] E)
    {U : Opens Fixed(a)} (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hpos : ∀ (z : Fixed(a)), z ∈ U → 0 < sliceDensity I a L z)
    (S : 𝓓'(U, ℂ)) (eigenvalue : ℂ)
    (heigen : ∀ f, S (fixedLieAlgebraRadialCasimirTest I hclass a ha
      (Module.finBasis ℝ (realAdjointFixedSubalgebra I a)) hσ hpos f) = eigenvalue * S f) :
    let B : LinearMap.BilinForm ℝ Fixed(a) := harishChandraFixedInvariantForm I hclass a
    let hB : B.Nondegenerate := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
    let hδ : ContDiffOn ℝ ∞ (fixedExponentialSliceHalfDensity I a L) U :=
      hσ.sqrt fun z hz => (hpos z hz).ne'
    let hδne (z : Fixed(a)) (hz : z ∈ U) := (Real.sqrt_pos.mpr (hpos z hz)).ne'
    let hP := contDiffOn_bilinFormLaplacianWeightPotential B hB hδ hδne
    let R := exponentialSliceSquareRootDistribution I a L hσ hpos S
    let A : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
      bilinFormLaplacianTestCLM B hB (Module.finBasis ℝ Fixed(a)) - localScalarMultiplierCLM hP
    ∀ f, R (A f) = eigenvalue * R f := by
  intro B hB hδ hδne hP R A f
  let m := localScalarMultiplierCLM hδ
  have hinter := DFunLike.congr_fun (bilinFormDensityRadialTestCLM_comp_sqrt B hB
    (harishChandraFixedInvariantForm_isSymm I hclass a) hσ hpos) f
  change fixedLieAlgebraRadialCasimirTest I hclass a ha
    (Module.finBasis ℝ (realAdjointFixedSubalgebra I a)) hσ hpos (m f) =
      m (A f) at hinter
  change S (m (A f)) = eigenvalue * S (m f)
  rw [← hinter]
  exact heigen (m f)

end Langlands.Archimedean
