# The order of an ideal sheaf at a point

Module `Hironaka.Scheme.IdealSheaf.Order.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The identity `ord_eq_ord_stalkIdeal` identifies sheaf order at x with the local-ring order of its stalk ideal. Thus `le_ord_iff` tests a finite lower bound r by containment in the r-th power of the maximal ideal, and `ord_anti` reverses ideal inclusion. A point lies in the support exactly when the stalk ideal is proper, which is equivalent to order at least one by `one_le_ord_iff`. Order zero is the complementary condition.

On a locally Noetherian scheme, `ord_eq_top_iff` characterizes infinite order by the zero stalk ideal, using the vanishing intersection of the maximal ideal powers. The unit ideal has order zero, while the zero ideal has infinite order.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
