import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterChoiceProof
import Langlands.BushnellKutzko.SimpleCharacterRestrictionProof
import Langlands.BushnellKutzko.SimpleCharacterTransferReduction
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Unique transfer of simple characters in one endomorphism algebra -/

namespace Langlands.BushnellKutzko

universe uF uV

/-- At equal normalized depth, every simple character has a unique transfer that
agrees with it on the intersection of the two character domains (BK93 (3.6.1)). -/
theorem simpleCharacterTransfer : SimpleCharacterTransferStatement.{uF, uV} :=
  simpleCharacterTransferReduction pureStratumSimpleApproximation
    simpleStratumGroupProperties simpleCharacterRestrictionTheorem simpleCharacterChoice

end Langlands.BushnellKutzko
