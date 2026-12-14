import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityProof

namespace Langlands.RealReductive

universe u v

/-- Harish-Chandra's jump relation at a noncompact imaginary root for Schwartz functions. -/
theorem invariantIntegralJumpRelation : InvariantIntegralJumpRelationStatement.{u, v} :=
  invariantIntegralJumpRelationReduction.{u, v} invariantIntegralRegularity
    invariantIntegralJumpIdentity

end Langlands.RealReductive
