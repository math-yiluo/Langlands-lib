# The principalization sequence commutes with closed embeddings when `E = ∅`

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.ClosedEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `BP_pushforward_of_closedEmbedding` compares triples on a closed immersion j : Y ↪ X when `TX.ClosedEmbedding TY j` gives the quotient-ideal and boundary compatibility and the ambient boundary index type is empty. Then `BP TX` is the pushforward of `BP TY` along j. The disjoining phase disappears on both sides, and mark-one order reduction commutes with this pushforward by comparing the dimension-indexed constructions at the ambient dimension.

`BP_eq_of_isEmpty` also gives equality of principalization sequences upon replacing one empty-index boundary by another on the same scheme and ideal. It uses invariance of the mark-one construction under changing the empty boundary. The embedding theorem does not cover arbitrary nonempty boundaries.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/ClosedEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
