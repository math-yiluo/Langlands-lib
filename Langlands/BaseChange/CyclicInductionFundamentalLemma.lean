import Langlands.BaseChange.CyclicInductionTraceReduction
import Langlands.BaseChange.CyclicInductionSphericalSlopeTrace

/-! # The fundamental lemma for unramified cyclic automorphic induction -/

namespace Langlands.BaseChange

universe u v

/-- Spherical matching for unramified cyclic induction in tame rank,
with the Henniart–Herb transfer factor. -/
theorem cyclicInductionFundamentalLemma : CyclicInductionFundamentalLemmaStatement.{u,v} :=
  cyclicInductionTraceReduction.{u,v} cyclicInductionSphericalSlopeTrace.{u,v}

end Langlands.BaseChange
