# Stabilisation along a coordinate inclusion

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Stabilize`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`affineSpaceTriple_closedEmbedding_coordInclFst` and `affineSpaceTriple_closedEmbedding_coordInclSnd` identify the two coordinate inclusions into affine (n + m)-space as closed embeddings of triples. Both triples have empty boundary, and the target ideal is the direct image of the source ideal. The nonvanishing-everywhere conditions for the two triples are supplied separately.

`BR_affine_stabilize_of_BP_eq_pushforward` treats the first coordinate inclusion over a characteristic-zero field. If the larger principalization sequence `BP` is the pushforward of the smaller one, composing any embedding into the smaller ambient with that inclusion leaves `BR_affine` unchanged. This is the restriction–pushforward comparison applied to the coordinate closed immersion; it assumes the principalization identity rather than proving it.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Stabilize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
