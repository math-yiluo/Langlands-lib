import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalConstantTermProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightProof
import Langlands.Representation.RealReductive.ConstantTermContinuity
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfTestEstimateProof
import Langlands.Representation.RealReductive.CompactCartanTestEstimateProof
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralOfConstant
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionProof

namespace Langlands.RealReductive

universe u v

/-- Regularity of Harish-Chandra's invariant integral on the ρ-cover of a θ-stable Cartan. -/
theorem invariantIntegralRegularity : InvariantIntegralRegularityStatement.{u, v} := by
  have compact := compactCartanInvariantIntegralOfTestEstimate.{u, v} compactCartanTestEstimate
  refine invariantIntegralRegularityReduction.{u, v} ?_ compact
    (parametricCompactCartanInvariantIntegralOfConstant compact)
    constantTermContinuity invariantIntegralLeviReduction
  intro A _ _ _ _ _ G _ _ _ R
  exact regularOrbitalWeightIntegrableReduction R
    (regularOrbitalIntegralTemperedReduction R (regularOrbitalConstantTerm R)
      constantTermContinuity (fun P => ellipticOrbitalWeight P.leviGroup))

end Langlands.RealReductive
