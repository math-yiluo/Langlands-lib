import Langlands.Endoscopy.CoTempered.MixedIrreducibleTrace
import Langlands.Endoscopy.CoTempered.RectangleQuotients

/-! # Reducing the single mixed block to two comparisons on general linear groups -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- Paired cuspidal reversal and the two rectangular quotient constructions
imply the twisted character identity for a single mixed block. -/
def MixedRectangleReductionStatement : Prop :=
  TwistedAubert.CuspidalReversalStatement.{u,l,u} →
    MixedOperators.RectangleQuotientsStatement.{u,l} →
      MixedIrreducibleTraceStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
