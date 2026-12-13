import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfTestEstimateProof
import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionProof
import Langlands.Representation.RealReductive.CompactCartanTestL1Proof
import Langlands.Representation.RealReductive.CompactCartanTestRadialProof
import Langlands.Representation.RealReductive.ConstantTermContinuity
import Langlands.Representation.RealReductive.EllipticOrbitalTemperedProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionProof
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralOfConstant
import Langlands.Representation.RealReductive.RegularOrbitalConstantTermProof
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionProof

/-! # Orbital convergence and the compact Cartan estimates for the invariant integral -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The convergence and elliptic inputs shared by the regularity and extension reductions. -/
theorem invariantIntegralAnalyticInputs :
    (∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] (G : Type v) [Group G]
      [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G),
      RegularOrbitalWeightIntegrableStatement R) ∧
    CompactCartanInvariantIntegralStatement.{u, v} ∧
    ParametricCompactCartanInvariantIntegralStatement.{u, v} := by
  have h := compactCartanInvariantIntegralOfTestEstimate.{u, v}
    (compactCartanTestEstimateReduction compactCartanTestL1 compactCartanTestRadial)
  refine ⟨?_, h, parametricCompactCartanInvariantIntegralOfConstant h⟩
  intro A _ _ _ _ _ G _ _ _ R
  exact regularOrbitalWeightIntegrableReduction R
    (regularOrbitalIntegralTemperedReduction R (regularOrbitalConstantTerm R) constantTermContinuity
      (fun P => ellipticOrbitalWeightReduction P.leviGroup (ellipticOrbitalTempered _)))

end Langlands.RealReductive
