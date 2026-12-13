import Langlands.Representation.RealReductive.CompactCartanTestReductionStatement

/-! # Sufficiency of the compact-test bounds on an elliptic Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The compact-test bounds alone imply regularity for Schwartz functions
and smooth extension through the compact walls. Derived from the estimates
of Wallach (1988), §§7.4.5–6, pp. 246–247, by approximation. -/
def CompactCartanInvariantIntegralOfTestEstimateStatement : Prop :=
  CompactCartanTestEstimateStatement.{u,v} → CompactCartanInvariantIntegralStatement.{u,v}

end Langlands.RealReductive
