import Langlands.BushnellKutzko.SimpleCharacterLabelBoundReduction
import Langlands.BushnellKutzko.SimpleCharacterClassCoverProof
import Langlands.BushnellKutzko.SimpleStratumLabelProof
import Langlands.BushnellKutzko.SimpleCharacterConjugationProof
import Langlands.BushnellKutzko.SimpleCharacterInvariantsProof

/-! # The principal-order label bound for simple characters (BK94 (2.5)) -/

namespace Langlands.BushnellKutzko

universe uF uV

/-- The label bound for simple characters in a principal order, BK94 (2.5). -/
theorem simpleCharacterLabelBound : SimpleCharacterLabelBoundStatement.{uF, uV} :=
  simpleCharacterLabelBoundReduction simpleCharacterClassCover simpleStratumLabel
    simpleCharacterConjugation simpleCharacterInvariants

end Langlands.BushnellKutzko
