# The weak transform and the boundary along the componentwise sequence

Module `Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a finite list of centres with product Z and a reduced initial boundary, `Hironaka.Sequence.boundarySeq_ofCenters_last'` compares the final reduced total boundary with that of the single blow-up of Z via any morphism over X to that blow-up. The universal property identifies this comparison with the canonical isomorphism. Induction identifies the final support with the inverse image of the union of the original boundary and all original centre supports; taking its vanishing ideal gives the equality. `boundarySeq_componentwiseSeq_last` uses this for the irreducible components of a regular centre on a Noetherian space; the centres of that sequence are then irreducible and regular (`irreducibleSpace_center_componentwiseSeq`, `isRegular_center_componentwiseSeq`).

In the characteristic-zero, smooth fixed-relative-dimension setting, `IsOrderSeq.markedTransformSeq_last_eq_colon` writes the final marked transform of an exact-order sequence as the colon of the total pullback by the dth power of the product of all centres pulled back to the last stage. This follows by exact division at each step and composition of colons. For pairwise disjoint centres whose product defines a smooth subscheme of exact order d for J, `weakTransformSeq_ofCenters_last'` compares the iterated weak transform with the pullback of the single weak transform. Both are the same colon, and the marked transforms equal the weak transforms under the order condition. `isOrderSeq_componentwiseSeq` also gives an order-d sequence for the irreducible components of a smooth centre on a Noetherian scheme when the centre has exact order d and has simple normal crossings with the boundary. `weakTransformSeq_componentwiseSeq_last` is the weak-transform comparison for the components of such a smooth centre. See [Kol07, Definition 66] and [Kol07, Remark 67].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ComponentwiseTransforms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
