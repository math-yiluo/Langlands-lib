# The reduction to a D-balanced ideal

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Tuned`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed relative dimension over a characteristic-zero field, and let I have maximum order m ≥ 1. `Hironaka.BD.isOrderSeq_iff_tuned` equates the order-m condition on a blow-up sequence for I with the order-s(m) condition for the tuned ideal W at s(m), with the boundary unchanged. The proof passes through the order-at-least conditions using the exact maximum orders on both sides and applies the tuning equivalence.

For such a sequence, `le_ord_weakTransformSeq_iff_tuned` gives equality of marked cosupports at every stage and point after the two weak transforms. Rewrite them as marked transforms; the tuned ideal at the stage bounds the transform of W on one side, and a positive power of the original marked transform bounds it on the other. The power exponent is s(m)/m, so the order scaling cancels it. This compares threshold conditions, not the orders themselves. See [Kol07, Lemma 102] and [Kol07, Corollary 101].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Tuned.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
