import Langlands.Endoscopy.CoTempered.MixedRectangleTrace
import Langlands.Endoscopy.CoTempered.RectangleQuotientsProof
import Langlands.Endoscopy.TwistedAubert.CuspidalReversalProof

/-! # The twisted character identity for a single mixed block -/

namespace Langlands.Endoscopy.CoTempered
universe u t l

/-- The signed alternating trace for a single mixed block. -/
theorem mixedIrreducibleTrace : MixedIrreducibleTraceStatement.{u,t,l} :=
  mixedIrreducibleTrace_of_reversal.{u,t,l} TwistedAubert.cuspidalReversal.{u,l,u}
    MixedOperators.rectangleQuotients.{u,l}

end Langlands.Endoscopy.CoTempered
