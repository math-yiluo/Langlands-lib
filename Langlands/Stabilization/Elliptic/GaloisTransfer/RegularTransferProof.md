# Kottwitz §6.10(b) for Galois elliptic triples

This module proves `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer`) as the theorem `Langlands.Stabilization.Elliptic.GaloisTransfer.regularTransfer`. The statement is the assignment of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384, for a general Galois elliptic triple (`GaloisEllipticTriple`). An endoscopic elliptic stable class with strongly regular image in the quasi-split group $G$ has exactly one regular pair: a strongly regular elliptic rational stable class of $G$ together with an element of the Kottwitz group of its centralizer, with an admissible isomorphism over $F$ of the two centralizers and the prescribed restriction of $s$. The page of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer` explains the statement.

## Proof

The proof is a composition of results of the Library; the module contains no other argument.

1. `twistedTorusTransfer` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof`) proves `TwistedTorusTransferStatement` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransfer`), Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Corollary 2.2, printed p. 788, read on rational points.
2. `admissibleElliptic` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleElliptic`) proves `AdmissibleEllipticStatement`: a rational maximal torus of $G$ that receives a rational admissible isomorphism from an elliptic maximal torus of the endoscopic group is elliptic.
3. `rationalTransferExistenceTwistedReduction` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferExistenceTwistedReduction`) proves `RationalTransferExistenceTwistedReductionStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.TwistedTorusTransfer`). Applied to the results of steps 1 and 2 it gives `RationalTransferExistenceStatement`, the existence half: an endoscopic strongly regular elliptic representative with strongly regular image has a rational strongly regular elliptic representative of $G$ and an admissible isomorphism over $F$ of the two centralizers taking one point to the other.
4. `strongRepresentativeDescent` (module `Langlands.Stabilization.Elliptic.StrongRepresentativeDescent`) proves `StrongRepresentativeDescentStatement`.
5. `regularTransferReduction` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction`) proves that `RationalTransferExistenceStatement` and `StrongRepresentativeDescentStatement` imply `RegularTransferStatement`. It obtains a pair from the rational transfer (`exists_comesFrom`) and takes uniqueness from `regularPairUniqueness` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`).

So `regularTransfer` is `regularTransferReduction (rationalTransferExistenceTwistedReduction twistedTorusTransfer admissibleElliptic) strongRepresentativeDescent`.

## Imports

`Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferReduction`, `Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleElliptic`, `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferExistenceTwistedReduction`, `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof` and `Langlands.Stabilization.Elliptic.StrongRepresentativeDescent`.
