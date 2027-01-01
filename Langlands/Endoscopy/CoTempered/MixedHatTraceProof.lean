import Langlands.Endoscopy.CoTempered.MixedHatTraceReductionProof
import Langlands.Endoscopy.CoTempered.MixedSignedProof
import Langlands.Endoscopy.CoTempered.MixedIrreducibleSignTraceReductionProof
import Langlands.Endoscopy.CoTempered.MixedRectangleTrace
import Langlands.Endoscopy.CoTempered.RectangleQuotientsProof
import Langlands.Endoscopy.TwistedAubert.CuspidalReversalProof

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The twisted character identity on `Î_{ψ₀}` for a single mixed block
in the proof of AGIKMS Proposition 4.5.2. -/
theorem mixedHatTrace : MixedHatTraceStatement.{u,t,l} :=
  have hTrace : MixedIrreducibleTraceStatement.{u,t,l} :=
    mixedIrreducibleTrace_of_reversal.{u,t,l} TwistedAubert.cuspidalReversal.{u,l,u}
      MixedOperators.rectangleQuotients.{u,l}
  have hSign : MixedIrreducibleSignStatement.{u,t,l} :=
    mixedIrreducibleSignTraceReduction.{u,t,l} hTrace
  mixedHatTraceReduction.{u,t,l} mixedSigned.{u,t,l}.1 arthurRow.{u,t,l} hSign

end Langlands.Endoscopy.CoTempered
