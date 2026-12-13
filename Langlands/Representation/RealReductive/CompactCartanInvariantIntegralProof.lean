import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfTestEstimateProof
import Langlands.Representation.RealReductive.CompactCartanTestEstimateProof

/-! # The invariant integral on a compact Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

theorem compactCartanInvariantIntegral :
    CompactCartanInvariantIntegralStatement.{u,v} :=
  compactCartanInvariantIntegralOfTestEstimate compactCartanTestEstimate

end Langlands.RealReductive
