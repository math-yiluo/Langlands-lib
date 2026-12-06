# The componentwise blow-up sequence of a center: definitions

Module `Hironaka.Resolution.Algebraic.Kol07.Componentwise`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`AlgebraicGeometry.Scheme.BlowUpSequence.ofCenters` turns a list of c ideal sheaves on X into a blow-up sequence. In the successor case it blows up the first ideal and recursively uses the pullbacks of the remaining ideals; the centres are not strict transforms. `length_ofCenters` proves length c by induction. `DivisorFamily.prod_orderedComponent` identifies the product over ordered positions with the product over the family by reindexing. `IdealSheafData.componentwiseSeq` uses the listed reduced irreducible components of the closed subscheme of Z, in the chosen order of their generic points; it assumes finitely many such points and has one step per point (`length_componentwiseSeq`). These definitions do not assume regularity or assert independence of the indexing order.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Componentwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
