import Langlands.Endoscopy.CoTempered.ArthurRow
import Langlands.Endoscopy.CoTempered.MixedArtinRows
import Langlands.Endoscopy.CoTempered.MixedTemperedSignReduction
import Langlands.Endoscopy.TwistedAubert.ColumnWeylProof
import Langlands.Representation.Aubert.TerminalProductProof

universe u t l

namespace Langlands.Endoscopy.CoTempered

/-- Signed extensions for the isolated mixed block and for a family of Arthur rows. -/
theorem mixedSigned : MixedSignedStatement.{u,t,l} :=
  MixedOperators.RowContext.mixedSigned.{u,t,l}
    Aubert.ActualCutComplex.terminalProduct.{u,l} arthurRow.{u,t,l}
    (mixedTemperedSign_of_columnWeyl.{u,t,l} TwistedAubert.columnWeyl.{u,l,u})
    MixedOperators.RowContext.labels.{u,t,l}

end Langlands.Endoscopy.CoTempered
