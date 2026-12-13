import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionProof
import Langlands.Representation.RealReductive.SemiregularOrbitalDescent
import Langlands.Representation.RealReductive.RankOneOrbitalProfileProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralLeviReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalIntegralTemperedReductionProof
import Langlands.Representation.RealReductive.RegularOrbitalConstantTermProof
import Langlands.Representation.RealReductive.EllipticOrbitalWeightProof
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfTestEstimateProof
import Langlands.Representation.RealReductive.CompactCartanTestEstimateProof
import Langlands.Representation.RealReductive.ParametricCompactCartanInvariantIntegralOfConstant
import Langlands.Representation.RealReductive.ConstantTermContinuity
import Langlands.Representation.RealReductive.SchwartzCompactApproximation

namespace Langlands.RealReductive

universe u v

/-- The one-sided difference for each derivative word is given by the
transformed word on the second cover, with a common nonzero scalar. -/
theorem invariantIntegralJumpIdentity :
    InvariantIntegralJumpIdentityStatement.{u,v} := by
  have reg : InvariantIntegralRegularityStatement.{u,v} := by
    have hcompact : CompactCartanInvariantIntegralStatement.{u,v} :=
      compactCartanInvariantIntegralOfTestEstimate compactCartanTestEstimate
    apply invariantIntegralRegularityReduction
    · intro A _ _ _ _ _ G _ _ _ R
      apply regularOrbitalWeightIntegrableReduction R
      exact regularOrbitalIntegralTemperedReduction R (regularOrbitalConstantTerm R)
        constantTermContinuity (fun P => ellipticOrbitalWeight P.leviGroup)
    · exact hcompact
    · exact parametricCompactCartanInvariantIntegralOfConstant hcompact
    · exact constantTermContinuity
    · exact invariantIntegralLeviReduction
  exact invariantIntegralJumpIdentityReduction semiregularOrbitalDescent rankOneOrbitalProfile
    reg schwartzCompactApproximation

end Langlands.RealReductive
