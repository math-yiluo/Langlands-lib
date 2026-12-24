import Langlands.Stabilization.Elliptic.TwistedTorusTransfer
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps

/-! # Reduction of the rational transfer to the twisted torus transfer

For Galois elliptic triples, `RationalTransferExistenceStatement` follows from
`TwistedTorusTransferStatement` (Kottwitz (1982), Corollary 2.2) and
`AdmissibleEllipticStatement`; the other steps are proved in the Library. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

set_option autoImplicit false

/-- `TwistedTorusTransferStatement` and `AdmissibleEllipticStatement` give
`RationalTransferExistenceStatement` for Galois elliptic triples. -/
def RationalTransferExistenceTwistedReductionStatement : Prop :=
  Elliptic.TwistedTorusTransferStatement → AdmissibleEllipticStatement →
    RationalTransferExistenceStatement

end Langlands.Stabilization.Elliptic.GaloisTransfer
