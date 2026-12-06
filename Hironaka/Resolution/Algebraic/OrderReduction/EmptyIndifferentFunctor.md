# Indifference to empty boundary members for unmarked blow-up sequence functors

Module `Hironaka.Resolution.Algebraic.OrderReduction.EmptyIndifferentFunctor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`OrderSeqAssignment.IndifferentToEmptyMembers` requires equality of the assigned sequences on a triple and on its boundary with unit members removed along an order embedding. The ambient, ideal and mark stay fixed, and both triples must lie in the domain. `BDFamily.NilAtUnitMember` is the separate requirement that a boundary-clearing assignment over a characteristic-zero field return the empty sequence when the distinguished boundary ideal is the unit ideal. Indifference at matched positions alone does not imply this, since a deleted position need not have a match. `Triple.withBoundary` replaces the boundary of a triple together with its simple-normal-crossings proof.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/EmptyIndifferentFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
