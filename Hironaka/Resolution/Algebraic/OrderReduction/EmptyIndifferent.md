# Indifference of blow-up sequence functors to empty boundary members

Module `Hironaka.Resolution.Algebraic.OrderReduction.EmptyIndifferent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`DivisorFamily.nthIdx` identifies a position in the increasing enumeration of the finite ordered boundary with its member index. `OrderGeSeqAssignment.IndifferentToEmptyMembers` says that on marked triples deleting unit-ideal members along an order embedding leaves the assigned sequence unchanged, when both triples belong to the domain.

`BDFamily.IndifferentToEmptyMembers` imposes the corresponding property on a family of boundary-clearing assignments at one mark, over every characteristic-zero field. It compares the two assignments only at distinguished positions corresponding under the given embedding, and requires both triples to be in their respective boundary-clearing classes. No arbitrary permutation of boundary members or deletion of the distinguished position is part of this property.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/EmptyIndifferent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
