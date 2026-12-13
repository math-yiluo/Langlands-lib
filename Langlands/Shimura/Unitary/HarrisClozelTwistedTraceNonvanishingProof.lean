import Langlands.Shimura.Unitary.HarrisClozelLocalReductionProof
import Langlands.Shimura.Unitary.HarrisClozelLocalTraceProof
import Langlands.Shimura.Unitary.HarrisClozelLocalAssociationProof

namespace Langlands.Shimura.ClozelPadicPlace

/-- A nonzero twisted trace and a matching unitary test for the prescribed measures. -/
theorem harrisClozelTwistedTraceNonvanishing : HarrisClozelTwistedTraceNonvanishing :=
  harrisClozelLocalReduction harrisClozelLocalTrace harrisClozelLocalAssociation

end Langlands.Shimura.ClozelPadicPlace
