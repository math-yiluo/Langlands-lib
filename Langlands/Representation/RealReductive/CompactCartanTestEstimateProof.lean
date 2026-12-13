import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionProof
import Langlands.Representation.RealReductive.CompactCartanTestL1Proof
import Langlands.Representation.RealReductive.CompactCartanTestRadialProof

namespace Langlands.RealReductive

universe u v

/-- Uniform Schwartz seminorm bounds for word derivatives of the invariant integral
of a compactly supported test function on the regular elliptic rho-cover. -/
theorem compactCartanTestEstimate : CompactCartanTestEstimateStatement.{u, v} :=
  compactCartanTestEstimateReduction.{u, v} compactCartanTestL1.{u, v}
    compactCartanTestRadial.{u, v}

end Langlands.RealReductive
