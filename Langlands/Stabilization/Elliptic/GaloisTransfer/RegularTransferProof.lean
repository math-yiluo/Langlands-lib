import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction
import Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleElliptic
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferExistenceTwistedReduction
import Langlands.Stabilization.Elliptic.TwistedTorusTransferProof
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent

/-! # Kottwitz (1986), §6.10(b): rational transfer of strongly regular elliptic classes -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

/-- Kottwitz (1986), §6.10(b), for Galois elliptic triples: an endoscopic elliptic stable
class with strongly regular image has exactly one regular pair. The existence half comes
from the twisted torus transfer and the ellipticity step; uniqueness from the reduction. -/
theorem regularTransfer : RegularTransferStatement :=
  regularTransferReduction
    (rationalTransferExistenceTwistedReduction twistedTorusTransfer admissibleElliptic)
    strongRepresentativeDescent

end Langlands.Stabilization.Elliptic.GaloisTransfer
