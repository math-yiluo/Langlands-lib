import Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralWallJump

/-! # Smooth extension of the invariant integral -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Smooth extension under vanishing of the higher split-rank orbital integrals. -/
theorem invariantIntegralExtension : InvariantIntegralExtensionStatement.{u, v} := by
  obtain ⟨hw, hc, hp⟩ := invariantIntegralAnalyticInputs.{u, v}
  exact invariantIntegralExtensionReduction hw hc hp constantTermContinuity
    invariantIntegralLeviReduction invariantIntegralWallJump

end Langlands.RealReductive
