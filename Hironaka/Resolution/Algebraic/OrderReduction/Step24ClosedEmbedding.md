# Step 2.4 of order reduction: the marked triple on the hypersurface

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step24ClosedEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a divisor Y in the ambient of a triple, let the ambient ideal I be the direct image of an ideal J on Y. `isMaximalContact_one_of_eq_map` shows that Y has static contact at mark one: its ideal is the kernel of the closed immersion, contained in I, and the contact ideal at mark one equals I. If Y is smooth, `maxOrd_le_one_of_eq_map_smoothDivisor` proves maximum order at most one, using the divisor order along its support and the fact that I has unit stalk outside it; with dim X ≤ n, `bOClass_one_of_eq_map` then puts the triple in `BOClass n 1`.

With empty original boundary and the Step 2.2 data at mark one, the boundary-clearing prefix is empty and the transformed Y is the member at position zero. `closedEmbeddingTriple` is the marked triple on that member with J transported, with the boundary prescribed by `hypersurfaceTriple`, including the appended unit member. It requires J everywhere nonzero. `hasDimLE_closedEmbeddingTriple` bounds its dimension by n − 1 from the bound n on the starting ambient.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step24ClosedEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
