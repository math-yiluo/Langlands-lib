import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicOccurrenceEveryDatum
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisEveryDatumProof
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityPurityAssemblyProof
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum

/-! # The geometric endpoint with multiplicity for CM fields in universe zero -/

universe uV uW

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- The even-degree geometric endpoint with multiplicity for CM fields in `Type`. -/
theorem harrisEvenGeometricMultiplicityUniverseZero :
    HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW} :=
  harrisEvenGeometricMultiplicityPurityAssembly.{uV, uW}
    FiniteUnitary.harrisEvenOnePlaceDatum clozelAutomorphicOccurrenceEveryDatum
    harrisCohomologicalTransferGaloisEveryDatum.{uV}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
