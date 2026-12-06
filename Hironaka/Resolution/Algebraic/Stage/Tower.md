# The stage package and the recursion on the dimension bound

Module `Hironaka.Resolution.Algebraic.Stage.Tower`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`OrderReductionStage n` packages the ordinary and marked order-reduction data for every order and mark at bound `n`. `boOfBMO` constructs ordinary data at `n + 1` using the amalgam of marked sequences at `n`. Tuned restricted triples are in the amalgam's domain, and the amalgam provides terminal order reduction, smooth and field base-change compatibility, and indifference to empty boundary members. `boOfBMO_indifferentToEmptyMembers` gives the latter property for the new ordinary assignment as well.

`succOfBMO` uses the full new ordinary family to construct the marked family at `n + 1`. Thus `succ` needs only the marked part of the previous stage, as formalized by `succ_congr`. `tower` iterates this construction from a supplied dimension-zero stage; `tower_succ_bo` and `tower_succ_bmo` identify the two successor assignments. Agreement between different dimension bounds is not part of the recursive definition.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Tower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
