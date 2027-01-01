import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TorusTriple
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficientProof
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairExistenceProof

/-! # Transfer and coefficients of regular elliptic pairs of SL₂ -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

/-- The principal triple and the quadratic norm-one tori exhaust the active triples
for SL₂, with dictionary coefficients `1` and `1 / 4`, respectively. -/
theorem transfer : TransferStatement :=
  transfer_of_existence regularTransfer endoscopicPairCorrespondence regularCoefficient
    endoscopicPairExistence

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
