import Langlands.HarmonicAnalysis.Distribution.ProductTestKernel
import Langlands.Representation.Archimedean.HarishChandraExponentialChartRadialAction

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

section Product

variable {O Z : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Q : Opens O} {V : Opens Z}

/-- Multiply a test in the second parameter by a fixed scalar test in the first. -/
def fixedParameterProductTestCLM (χ : 𝓓(Q, ℝ)) :
    𝓓(V, ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ) :=
  let k := ContinuousLinearEquiv.prodComm ℝ O Z
  let h : k ⁻¹' (productTestDomain V Q : Set (Z × O)) = productTestDomain Q V := by
    ext p
    exact and_comm
  (openLinearTestPullbackCLM k h).comp
    (productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ))

@[simp]
theorem fixedParameterProductTestCLM_apply (χ : 𝓓(Q, ℝ)) (g : 𝓓(V, ℝ)) (p : O × Z) :
    fixedParameterProductTestCLM χ g p = χ p.1 * g p.2 := by
  rw [fixedParameterProductTestCLM, ContinuousLinearMap.comp_apply, openLinearTestPullbackCLM_apply,
    productKernelTestCLM_apply]
  rfl

theorem lineDerivCLM_fixedParameterProductTestCLM
    (χ : 𝓓(Q, ℝ)) (g : 𝓓(V, ℝ)) (v : Z) :
    TestFunction.lineDerivCLM ℝ (0, v) (fixedParameterProductTestCLM χ g) =
      fixedParameterProductTestCLM χ (TestFunction.lineDerivCLM ℝ v g) := by
  ext p
  rw [lineDerivCLM_smoothTest_apply, fixedParameterProductTestCLM_apply, lineDerivCLM_smoothTest_apply]
  let F := ContinuousLinearMap.fst ℝ O Z
  let S := ContinuousLinearMap.snd ℝ O Z
  have hχ := (χ.contDiff.differentiable (by simp) (F p)).hasFDerivAt.comp p F.hasFDerivAt
  have hg := (g.contDiff.differentiable (by simp) (S p)).hasFDerivAt.comp p S.hasFDerivAt
  have h := (hχ.mul hg).fderiv
  change fderiv ℝ (fun p : O × Z => χ p.1 * g p.2) p = _ at h
  rw [funext fun q => fixedParameterProductTestCLM_apply χ g q, h]
  change χ p.1 * fderiv ℝ g p.2 v + g p.2 * fderiv ℝ χ p.1 0 = _
  rw [map_zero, mul_zero, add_zero]

theorem localScalarMultiplierCLM_fixedParameterProductTestCLM [FiniteDimensional ℝ O] [FiniteDimensional ℝ Z]
    {ρ : O × Z → ℝ} {j : O → ℝ} {σ : Z → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (productTestDomain Q V)) (hj : ContDiffOn ℝ ∞ j Q)
    (hσ : ContDiffOn ℝ ∞ σ V)
    (heq : EqOn ρ (fun p => j p.1 * σ p.2) (productTestDomain Q V))
    (χ : 𝓓(Q, ℝ)) (g : 𝓓(V, ℝ)) :
    localScalarMultiplierCLM hρ (fixedParameterProductTestCLM χ g) =
      fixedParameterProductTestCLM (localScalarMultiplierCLM hj χ) (localScalarMultiplierCLM hσ g) := by
  ext p
  by_cases hp : p ∈ productTestDomain Q V
  · simp only [localScalarMultiplierCLM_apply, fixedParameterProductTestCLM_apply, heq hp]
    ring
  · exact ((localScalarMultiplierCLM hρ (fixedParameterProductTestCLM χ g)).zero_on_compl hp).trans
      ((fixedParameterProductTestCLM (localScalarMultiplierCLM hj χ)
        (localScalarMultiplierCLM hσ g)).zero_on_compl hp).symm

end Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

/-- The quadratic divergence on the fixed Lie algebra with density `σ`. -/
def fixedLieAlgebraDensityCasimirTest
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {V : Opens Fixed(a)} {σ : Fixed(a) → ℝ} (hσ : ContDiffOn ℝ ∞ σ V) :
    𝓓(V, ℝ) →L[ℝ] 𝓓(V, ℝ) :=
  let d := (harishChandraFixedInvariantForm I hclass a).dualBasis
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c
  let w (i : κ) : Fixed(a) := d i
  let v (i : κ) : Fixed(a) := c i
  ∑ i : κ, (TestFunction.lineDerivCLM ℝ (v i) : 𝓓(V, ℝ) →L[ℝ] 𝓓(V, ℝ)).comp
    ((localScalarMultiplierCLM hσ).comp (TestFunction.lineDerivCLM ℝ (w i)))

set_option maxHeartbeats 2000000 in
/-- On product tests a separated chart density acts by multiplying the orbit
    test and taking the fixed Lie algebra divergence of the slice test. -/
theorem fixedParameterDensityCasimirTest_fixedParameterProductTestCLM
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {Q : Opens Orbit(a)} {V : Opens Fixed(a)}
    {ρ : Params(a) → ℝ} {j : Orbit(a) → ℝ} {σ : Fixed(a) → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (productTestDomain Q V)) (hj : ContDiffOn ℝ ∞ j Q)
    (hσ : ContDiffOn ℝ ∞ σ V)
    (hfactor : EqOn ρ (fun p => j p.1 * σ p.2) (productTestDomain Q V))
    (χ : 𝓓(Q, ℝ)) (g : 𝓓(V, ℝ)) :
    fixedParameterDensityCasimirTest I hclass a ha c hρ (fixedParameterProductTestCLM χ g) =
      fixedParameterProductTestCLM (localScalarMultiplierCLM hj χ)
        (fixedLieAlgebraDensityCasimirTest I hclass a ha c hσ g) := by
  unfold fixedParameterDensityCasimirTest fixedLieAlgebraDensityCasimirTest
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w : Fixed(a) := (harishChandraFixedInvariantForm I hclass a).dualBasis
    (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c i
  let v : Fixed(a) := c i
  change TestFunction.lineDerivCLM ℝ (0, v) (localScalarMultiplierCLM hρ
    (TestFunction.lineDerivCLM ℝ (0, w) (fixedParameterProductTestCLM χ g))) =
      fixedParameterProductTestCLM (localScalarMultiplierCLM hj χ)
        (TestFunction.lineDerivCLM ℝ v (localScalarMultiplierCLM hσ (TestFunction.lineDerivCLM ℝ w g)))
  rw [lineDerivCLM_fixedParameterProductTestCLM,
    localScalarMultiplierCLM_fixedParameterProductTestCLM hρ hj hσ hfactor,
    lineDerivCLM_fixedParameterProductTestCLM]

end Langlands.Archimedean
