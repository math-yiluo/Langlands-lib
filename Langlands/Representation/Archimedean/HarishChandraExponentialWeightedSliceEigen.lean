import Langlands.Representation.Archimedean.HarishChandraExponentialSliceConstantPotential
import Langlands.Representation.Archimedean.RealAdjointCentralizerPolynomialDescent
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function LieAlgebra MeasureTheory Module NormedSpace Polynomial TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

open private restrictOpen_isInvariantUnderLinearFields from
  Langlands.Representation.Archimedean.RealAdjointCentralizerPolynomialDescent
open private sliceDensity from Langlands.Representation.Archimedean.HarishChandraExponentialSliceWeighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

private abbrev quadraticFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => quadraticFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

variable (hclass : IsHarishChandraClass (G := G) I) (a : G)

local notation "B" => harishChandraFixedInvariantForm I hclass a
local notation "c" => finBasis ℝ (quadraticFixedModule I a)

/-- Infinitesimal adjoint invariance and a constant quadratic eigen-equation
    on an open domain in a fixed Lie algebra. -/
def IsExponentialSliceQuadraticEigenDistribution
    (ha : IsCompl Orbit(a) (LinearMap.ker (D(a))))
    {U : Opens Fixed(a)} (T : 𝓓'(U, ℂ)) (eigenvalue : ℂ) : Prop :=
  IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I a ha) T ∧
    bilinFormLaplacianDistributionAction (B) (harishChandraFixedInvariantForm_nondegenerate I hclass a ha)
      c T = eigenvalue • T

omit [I.Boundaryless] [T2Space G] in
/-- The first-degree annihilator attached to a constant quadratic eigen-equation. -/
theorem IsExponentialSliceQuadraticEigenDistribution.annihilator
    {ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))}
    {U : Opens Fixed(a)} {T : 𝓓'(U, ℂ)} {eigenvalue : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T eigenvalue) :
    IsBilinFormLaplacianPolynomialAnnihilator (B)
      (harishChandraFixedInvariantForm_nondegenerate I hclass a ha) c T (X - C eigenvalue) := by
  unfold IsBilinFormLaplacianPolynomialAnnihilator
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, hT.2, sub_self]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1300000 in
/-- On a neighborhood of zero the half-density-weighted slice distribution
    satisfies the constant quadratic eigen-equation. -/
theorem exists_exponentialSliceSquareRootDistribution_quadratic_eigen
    (μ : Measure G) [μ.IsHaarMeasure] (ha : IsCompl Orbit(a) (LinearMap.ker (D(a))))
    (L : Params(a) ≃L[ℝ] E) {U : Opens Fixed(a)} (hU : (0 : Fixed(a)) ∈ U)
    (hσ : ContDiffOn ℝ ∞ (sliceDensity I a L) U)
    (hpos : ∀ z : Fixed(a), z ∈ U → 0 < sliceDensity I a L z)
    (S : 𝓓'(U, ℂ)) (hS : IsInvariantUnderLinearFields (exponentialSliceFixedAdjointField I a ha) S)
    (eigenvalue : ℂ)
    (heigen : ∀ f, S (fixedLieAlgebraRadialCasimirTest I hclass a ha
      (Module.finBasis ℝ (realAdjointFixedSubalgebra I a)) hσ hpos f) = eigenvalue * S f) :
    ∃ (V : Opens Fixed(a)) (hVU : V ≤ U), 0 ∈ V ∧
      IsExponentialSliceQuadraticEigenDistribution I hclass a ha
        (restrictOpenDistribution hVU (exponentialSliceSquareRootDistribution I a L hσ hpos S))
        (eigenvalue + (exponentialSliceDensityPotentialAtZero I hclass a ha L : ℂ)) := by
  let k := exponentialSliceDensityPotentialAtZero I hclass a ha L
  let P := exponentialSliceDensityPotential I hclass a ha L
  let R := exponentialSliceSquareRootDistribution I a L hσ hpos S
  let hB := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  have hP : ContDiffOn ℝ ∞ P U := contDiffOn_exponentialSliceDensityPotential I hclass a ha L hσ hpos
  have hUp : ∀ᶠ z : Fixed(a) in 𝓝 0, z ∈ U := U.isOpen.mem_nhds hU
  have hPk : ∀ᶠ z : Fixed(a) in 𝓝 0, P z = k :=
    eventuallyEq_exponentialSliceDensityPotential_atZero I hclass μ a ha L hU hσ hpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hUp.and hPk)
  let V : Opens Fixed(a) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hVU : V ≤ U := fun _ hz => (hball hz).1
  let j : 𝓓(V, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.monoCLM ℝ
  refine ⟨V, hVU, Metric.mem_ball_self hr, ?_, ?_⟩
  · exact restrictOpen_isInvariantUnderLinearFields hVU
      (isInvariantUnderLinearFields_exponentialSliceSquareRootDistribution I hclass a ha L hσ hpos hS)
  · apply DFunLike.ext
    intro f
    have hj : (j f : Fixed(a) → ℝ) = f := by simp [j, hVU]
    have hm : localScalarMultiplierCLM hP (j f) = k • j f := by
      ext z
      rw [localScalarMultiplierCLM_apply]
      change (j f) z * P z = k * (j f) z
      by_cases hz : z ∈ V
      · rw [(hball hz).2, mul_comm]
      · have hz' : (j f) z = 0 := (congrFun hj z).trans (TestFunction.zero_on_compl _ hz)
        rw [hz', zero_mul, mul_zero]
    have he := eval_exponentialSliceSquareRootDistribution_quadratic_sub_potential I hclass a ha L
      hσ hpos S eigenvalue heigen (j f)
    change R (bilinFormLaplacianTestCLM (B) hB c (j f) -
      localScalarMultiplierCLM hP (j f)) = eigenvalue * R (j f) at he
    rw [hm, map_sub, map_smul] at he
    have he' : R (bilinFormLaplacianTestCLM (B) hB c (j f)) - (k : ℂ) * R (j f) =
        eigenvalue * R (j f) := he
    have hR := DFunLike.congr_fun
      (restrictOpenDistribution_bilinFormLaplacianDistributionAction hVU (B) hB c R) f
    change R (bilinFormLaplacianTestCLM (B) hB c (j f)) = _ at hR
    change bilinFormLaplacianDistributionAction (B) hB c (restrictOpenDistribution hVU R) f =
      (eigenvalue + (k : ℂ)) * R (j f)
    exact hR.symm.trans ((sub_eq_iff_eq_add.mp he').trans (by ring))

end Langlands.Archimedean
