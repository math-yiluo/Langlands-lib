# The globalised order-reduction functor is indifferent to empty boundary members

Module `Hironaka.Resolution.Algebraic.OrderReduction.EmptyIndifferentGlobal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over characteristic-zero fields, `functor_indifferentToEmptyMembers` transfers the two boundary-clearing properties to the global ordinary order-reduction assignment: for every mark the input must ignore deletion of unit boundary members at matched positions and return the empty sequence at a distinguished unit member. For a nonempty ambient, choose a surjective local cover carrying maximal contact. The cover works for the reduced boundary as well, and the given erasure of unit members pulls back. The local maximal-contact sequences agree there, and injectivity of sequence pullback along the surjection gives equality globally. Over an empty ambient both sequences have no centers.

`data_indifferentToEmptyMembers` applies the result to the boundary-clearing data built from a lower-dimensional marked assignment with domain at the tuned marks, terminal order drop, smooth and field-change compatibility, and indifference to empty members. The two boundary-clearing properties are supplied by the properties of those constructed data.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/EmptyIndifferentGlobal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
