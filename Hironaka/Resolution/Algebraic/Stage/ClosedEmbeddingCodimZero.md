# Claim 71.2 when a component of `X` lies inside `Y`

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingCodimZero`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let `j : Y ↪ X` be a closed embedding of smooth triples over a characteristic-zero field. If the embedding is over the field, `smooth_ker_subschemeι_comp` identifies its scheme-theoretic image with the smooth source, and `stalkIdeal_ker_eq_bot_of_two_le_ord` shows that order at least two of the defining ideal forces the stalk ideal to vanish. The proof uses the conormal generators for the smooth closed subscheme: positive local codimension would give a generator of order one. `exists_isClosed_stalkIdeal_ker_eq_bot` passes to a closed specialization using upper semicontinuity of order, and `smoothOfRelativeDimension_eq_of_stalkIdeal_ker_eq_bot` compares the two smooth relative dimensions by identifying their local rings there.

`seq_eq_pushforward_of_not_maxOrd_ker_le_one`: for a closed embedding of marked triples `j : TY ↪ TX` with empty boundary, `TX` in `BMOClass (n + 1) 1` and `¬ max-ord(ker j) ≤ 1`, the mark-1 functor of the tower's stage `n + 1` (over any base stage) satisfies `BMO(TX) = j_* BMO(TY)`, the identity of Claim 71.2 ([Kol07, 108]) in this case. The dimensions of `X` and `Y` agree by the preceding results. The zero section puts both schemes into `X × A¹` as smooth divisors of the same auxiliary triple. Apply the hypersurface case to both embeddings, then cancel pushforward along the zero section and use tower coherence to return to the original dimension bound. This two-hypersurface argument is not in the sources.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingCodimZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
