import Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralWallJump

/-! # Smooth extension of the invariant integral in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Smooth extension under vanishing of the higher split-rank orbital integrals. -/
theorem invariantIntegralExtensionRankOne : InvariantIntegralExtensionRankOneStatement.{u, v} := by
  obtain ⟨hw, hc, hp⟩ := invariantIntegralAnalyticInputs.{u, v}
  exact invariantIntegralExtensionRankOneReduction hw hc hp constantTermContinuity
    invariantIntegralLeviReduction invariantIntegralWallJump

end Langlands.RealReductive
