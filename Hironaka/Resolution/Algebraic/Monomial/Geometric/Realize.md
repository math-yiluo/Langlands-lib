# The realisation invariant along the fold

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Realize`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, let a valid piece family on a quasi-compact smooth scheme of bounded relative dimension realize a simple-normal-crossings boundary. `realizeAux_invariant` follows any run of the combinatorial state through its geometric realization. At each stage the transformed boundary is SNC, the ambient is smooth with the same dimension bound, and the stage pieces realize that boundary and form valid data. Their state is the fold of the first i centres of the run into the initial state. The proof is an induction on the list of centres; each step uses the one-step transition of the piece family (validity, realization, and agreement of the state with the combinatorial blow-up), the fact that the total transform of an SNC boundary under a centre with simple normal crossings is SNC, and smoothness of the blow-up of a smooth centre.

`valid_stagePieces`, `realize_invariant`, `realizes_stagePieces`, `isSnc_totalTransformSeq_realize` and `exists_smoothOfRelativeDimension_stageMap_realize` specialize this to `realize`, the run of Step 3. `exists_center_realize_eq` says that the i-th centre is the nonempty choice `choice r` (r ≥ 1) of the stage state. `realize_noEmptyCenters`: no centre of `realize` is the unit ideal, so no empty blow-up has to be deleted ([Kol07, 32]); the choice is a nonempty set of faces of the stage nerve, so the corresponding centre is nonempty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Realize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
