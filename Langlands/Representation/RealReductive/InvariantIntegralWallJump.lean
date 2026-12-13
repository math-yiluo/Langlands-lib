import Langlands.Representation.RealReductive.InvariantIntegralAnalyticInputs
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.RankOneOrbitalProfileProof
import Langlands.Representation.RealReductive.SchwartzCompactApproximation
import Langlands.Representation.RealReductive.SemiregularOrbitalDescent

/-! # The wall relation for the smooth extension reductions -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The jump input for the extension reductions, with the same measures as in descent. -/
theorem invariantIntegralWallJump : InvariantIntegralJumpRelationStatement.{u, v} := by
  obtain ⟨hw, hc, hp⟩ := invariantIntegralAnalyticInputs.{u, v}
  have hReg := invariantIntegralRegularityReduction hw hc hp constantTermContinuity
    invariantIntegralLeviReduction
  exact invariantIntegralJumpRelationReduction hReg
    (invariantIntegralJumpIdentityReduction semiregularOrbitalDescent rankOneOrbitalProfile hReg
      schwartzCompactApproximation)

end Langlands.RealReductive
