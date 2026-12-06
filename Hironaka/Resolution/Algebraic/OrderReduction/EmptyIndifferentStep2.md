# Step 2 of order reduction is indifferent to empty boundary members

Module `Hironaka.Resolution.Algebraic.OrderReduction.EmptyIndifferentStep2`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`erasureCount` counts surviving initial boundary indices before a given position of the larger family. `step21Seq_indifferent` compares a prefix of boundary clearing with the prefix of this length in the smaller boundary. At a surviving position, the transformed distinguished members still correspond under the induced erasure of the total transforms, and the input indifference identifies the two rounds. At a deleted position the transformed ideal is still the unit ideal, so the assumed `NilAtUnitMember` property skips the round.

`step22Seq_indifferent_aux` compares the next step on a common sequence: the exceptional-family correspondence and the common appended contact hypersurface match the distinguished position even if its numerical index changes. Where retuning is active, the comparison is the input indifference at the tuned mark; otherwise both values are empty. `step2Seq_indifferent` assembles the two steps. Over a characteristic-zero field with a smooth hypersurface of maximal contact, `maxContactCase_indifferentToEmptyMembers` applies this at the tuned data when the order equals the mark; below the mark the maximal-contact construction is already empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/EmptyIndifferentStep2.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
