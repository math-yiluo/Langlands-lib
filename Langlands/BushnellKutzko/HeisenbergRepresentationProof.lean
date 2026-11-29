import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Heisenberg representations of a simple character -/

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂

/-- Bushnell–Kutzko (5.1.1) on the Heisenberg representation of a simple character. -/
theorem heisenbergRepresentation :
    HeisenbergRepresentationStatement.{uF, uV, uW, uW₁, uW₂} :=
  heisenbergRepresentation_of.{uF, uV, uW, uW₁, uW₂}
    simpleCharacterPairing simpleCharacterIntertwining simpleStratumGroupProperties

end Langlands.BushnellKutzko
