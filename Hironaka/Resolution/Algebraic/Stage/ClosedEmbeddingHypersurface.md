# Claim 71.2, the hypersurface case

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingHypersurface`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `tower_bmo_one_eq_pushforward_of_isSmoothDivisor_ker` proves the mark-one closed-embedding identity for a smooth hypersurface. If `TX` is in `BMOClass (n + 1) 1` with empty boundary, `j : TY ↪ TX` is a closed embedding of marked triples, and `ker j` is a smooth divisor (which allows an empty `Y`), then the mark-one functor of the tower's stage `n + 1`, over any base stage, takes on `TX` the pushforward along `j` of its value on `TY`. This is an equality of sequences, not merely an identification of final spaces.

Below order one both ideals are unit ideals and both sequences are empty. At order one the hypersurface is maximal contact and the empty-boundary comparison identifies the marked and ordinary assignments. The local ordinary construction has empty Step 2.1 and reduces to the lower-dimensional marked assignment on the hypersurface. `bmo_one_eq_pushforward_of_eq_nil_aux` performs this last comparison, transporting the restricted data back to `TY`; tower coherence allows `TY` to be evaluated at the smaller bound.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingHypersurface.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
