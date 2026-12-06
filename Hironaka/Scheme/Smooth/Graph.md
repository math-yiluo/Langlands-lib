# The graph of two coordinate systems: the definitions

Module `Hironaka.Scheme.Smooth.Graph`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For two étale coordinate systems c and c' on the same affine open U, `EtaleCoordinates.graph` is the fiber product of their maps from U to affine space. The maps `graphFst` and `graphSnd` are the two projections, and `graphToProd` maps to the product over k. The graph equalizes the first coordinate map on the first factor with the second coordinate map on the second factor.

An `EtaleNbhdPair` stores a common source and two étale maps to X sending the chosen point to p, each inducing an isomorphism on residue fields there. The coordinate-specific `EtaleCoordinates.NbhdPair` works over U and additionally requires equality of the pulled-back coordinate sections. The construction `NbhdPair.toEtaleNbhdPair` composes the two maps with the open inclusion into X.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/Graph.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
