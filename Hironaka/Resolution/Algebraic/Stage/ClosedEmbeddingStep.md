# Claim 71.2: the induction step through a hypersurface

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingStep`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`seq_eq_pushforward_of_hypersurfaceCover` proves the mark-one compatibility at dimension bound `n + 1` from compatibility at `n`, provided a `HypersurfaceCover` is given for the empty-boundary marked embedding. On the cover it applies the smooth-divisor identity to `H ↪ X′` and the induction hypothesis to `Y′ ↪ H`. Coherence aligns the stages, pushforwards compose, and pullback along the smooth surjection detects equality downstairs.

`seq_eq_pushforward_of_maxOrd_ker_le_one` obtains the necessary cover from the bound on the defining ideal and treats empty ambient separately. `seq_eq_pushforward_of_isEmpty` handles empty source using unit ideals, and `seq_eq_pushforward_of_hasDimLE_zero` uses the dimension-zero emptiness of admissible sequences. The stage comparisons are over a characteristic-zero field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
