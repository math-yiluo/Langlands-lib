# The input piece family, the face through a point, the centres of the fold

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Input`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`faceAt_mem_nerve` shows that for a family realizing E, the pieces through a point of the support of E give a face of the nerve. They are live, have a common point, and there is at least one such piece by the support identity. `ofDivisorFamily_realizes` verifies that the family enumerating the irreducible components of each member of an SNC boundary realizes that boundary. The generic-point closures cover each member, and different components of the same regular member are disjoint.

`realizeAux_center` identifies the i-th center in the realization of any supplied list of face families with `centerOf` applied to the i-th list entry on the stage-i piece family. It follows by recursing through the list and the stage index.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Input.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
