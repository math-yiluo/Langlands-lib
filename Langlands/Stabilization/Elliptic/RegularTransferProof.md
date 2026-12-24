# Kottwitz §6.10(b) for split elliptic triples

This module proves `Langlands.Stabilization.Elliptic.RegularTransferStatement` (module `Langlands.Stabilization.Elliptic.RegularTransfer`) as the theorem `Langlands.Stabilization.Elliptic.regularTransfer`. The statement is the assignment of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384, for an elliptic triple whose L-action is split (`EllipticTriple`). An endoscopic elliptic stable class with strongly regular image in the quasi-split group $G$ has exactly one regular pair: a strongly regular elliptic rational stable class of $G$ together with an element of the Kottwitz group of its centralizer, with an isomorphism over $F$ of the two centralizers that is admissible, takes one point to the other, and gives the prescribed restriction of $s$. The page of `Langlands.Stabilization.Elliptic.RegularTransfer` explains the statement.

## Proof

The statement is the special case of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer`) for the Galois elliptic triple `A.toGalois` attached to a split triple `A` (`Langlands.Stabilization.Elliptic.EllipticTriple.toGalois`, module `Langlands.Stabilization.Elliptic.GaloisTriple`). That statement is proved in the Library by `Langlands.Stabilization.Elliptic.GaloisTransfer.regularTransfer` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof`).

The triple `A.toGalois` has the endoscopic group `A.H`, the dual model `A.model` and the element `s` of `A`; its extension datum is `ExtensionDatum.ofSplit` of the split datum of `A`. So `HasStrongImage`, `EndoscopicClasses` and `ComesFrom` of the two statements, which differ only in the type of the triple, agree by unfolding definitions. The proof is the term

`fun M hq hsc A z => GaloisTransfer.regularTransfer M hq hsc A.toGalois z`,

which Lean accepts with no rewriting.

## Imports

`Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof`.
