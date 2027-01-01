import Langlands.Endoscopy.CoTempered.MixedTemperedSignReduction
import Langlands.Endoscopy.TwistedAubert.ColumnWeylProof

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The terminal sign from a tempered Arthur row to the row of the swapped
family, in the direction of AGIKMS Proposition 4.1.3 used in the mixed comparison. -/
theorem mixedTemperedSign : MixedTemperedSignStatement.{u,t,l} :=
  mixedTemperedSign_of_columnWeyl TwistedAubert.columnWeyl.{u,l,u}

end Langlands.Endoscopy.CoTempered
