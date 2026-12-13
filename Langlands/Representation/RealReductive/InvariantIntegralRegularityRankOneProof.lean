import Langlands.Representation.RealReductive.InvariantIntegralAnalyticInputs
import Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneReductionProof

/-! # Regularity of the invariant integral in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Regularity of Harish-Chandra's invariant integral in split rank at most one. -/
theorem invariantIntegralRegularityRankOne : InvariantIntegralRegularityRankOneStatement.{u, v} := by
  obtain ⟨hw, hc, hp⟩ := invariantIntegralAnalyticInputs.{u, v}
  exact invariantIntegralRegularityRankOneReduction hw hc hp constantTermContinuity
    invariantIntegralLeviReduction

end Langlands.RealReductive
