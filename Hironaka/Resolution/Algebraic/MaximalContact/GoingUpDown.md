# Corollary 85: going up and down

Module `Hironaka.Resolution.Algebraic.MaximalContact.GoingUpDown`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`IsSubfamilyVia` records an injection of boundary indices preserving the component ideals. The normal-crossings condition with a center passes to a subfamily, and the relation persists under total transform by matching the appended exceptional member with itself. `IsOrderSeq.empty_of_isOrderSeq` therefore drops the initial boundary from an exact-order sequence while retaining the successive exceptional members.

For a smooth fixed-dimensional ambient over a characteristic-zero field, `IsDBalanced.bijOn_pushforward` ([Kol07, Corollary 85]) gives a bijection by pushing forward from a smooth divisor H: order-≥m sequences on the restricted marked data correspond to exact-order-m sequences on the ambient triple. The ideal is D-balanced with maximum order m, and adjoining H to the boundary is simple normal crossings. Dynamic maximal contact places the ambient centers in the strict transforms of H after dropping the initial boundary. Going up (Theorem 84, `IsDBalanced.isOrderSeq_pushforward`) shows that pushforward lands in the right set, pushforward is injective, and going down shows that every ambient sequence is the pushforward of its restriction to H. `IsDBalanced.bijOn_pushforward_of_isMaximalContact` takes static contact and m ≥ 1 instead. Both signatures retain the condition of order below m at each generic point of H, although these proofs do not use that hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/GoingUpDown.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
