# The cosupport under a blow-up whose center lies in it

Module `Hironaka.Resolution.Algebraic.Kol07.CosuppTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.stalkIdeal_weakTransform_of_notMem` identifies the weak-transform stalk off the exceptional support with the pullback stalk, since the exceptional divisor ideal there is the unit ideal. `ord_weakTransform_of_notMem` then identifies its order with the order at the image by the stalk isomorphism. If the centre is contained in the order-m cosupport, `le_ord_of_le_ord_weakTransform` sends the transformed cosupport into the original one: off the exceptional divisor use equality of orders, and on it use the centre hypothesis.

On a locally Noetherian scheme, with the centre Z again in cosupp(I, m), `disjoint_cosupp_strictTransform_of_disjoint`: if the support of an ideal sheaf D is disjoint from cosupp(I, m), then the support of its strict transform (`hironakaStrictTransform`) is disjoint from the order-m cosupport of the weak transform, since that support lies in the preimage of the support of D. `disjoint_cosupp_strictTransformSeq_last_of_disjoint` inducts this along a blow-up sequence satisfying `IsOrderSeq` for (J, m) on a scheme smooth of relative dimension n over a characteristic-zero field: the order-m cosupport of the final weak transform of J is disjoint from the final strict transform of D. The order-sequence condition supplies containment of each centre in the current cosupport. See [Kol07, Definition 66] and [Kol07, 104, Step 2.1].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/CosuppTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
