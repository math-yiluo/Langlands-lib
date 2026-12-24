import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof

/-! # Kottwitz (1986), §6.10(b), for split elliptic triples -/

namespace Langlands.Stabilization.Elliptic

/-- Kottwitz (1986), §6.10(b), for elliptic triples with a split L-action: the case of
`GaloisTransfer.regularTransfer` for the Galois elliptic triple `A.toGalois`, which has the
same endoscopic group, dual model and element `s` as `A`. -/
theorem regularTransfer : RegularTransferStatement :=
  fun M hq hsc A z => GaloisTransfer.regularTransfer M hq hsc A.toGalois z

end Langlands.Stabilization.Elliptic
