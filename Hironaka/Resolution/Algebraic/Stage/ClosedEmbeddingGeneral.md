# Claim 71.2 for the stage functors of the tower

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingGeneral`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `tower_bmo_one_eq_pushforward_closedEmbedding_aux` identifies the mark-one tower sequence of an ambient marked triple with the pushforward of the source sequence along a closed embedding of marked triples with empty ambient boundary. It holds for every dimension stage and any base stage of dimension zero. In dimension zero both sequences are empty. In the successor step the case `maxOrd (ker j) ≤ 1` reduces through a local smooth hypersurface to the preceding stage, and the other case uses the codimension-zero comparison. `tower_bmo_one_commutesWithClosedEmbeddingsOfEmptyDivisor` restates this, [Kol07, Claim 71.2], as the predicate `CommutesWithClosedEmbeddingsOfEmptyDivisor` of [Kol07, 34.3] for the stage-`n` functor at mark one.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingGeneral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
