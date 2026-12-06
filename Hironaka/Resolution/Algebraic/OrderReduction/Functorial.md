# Step 1 of order reduction: the reduced functor inherits clauses (1) and (2)

Module `Hironaka.Resolution.Algebraic.OrderReduction.Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Under a smooth pullback the pointwise order agrees with the order at the image, so the maximal order cannot increase (`maxOrd_comap_le_of_smooth`); under any surjective morphism it cannot decrease (`maxOrd_le_maxOrd_comap_of_surjective`). For a change of fields from characteristic zero between smooth schemes, `maxOrd_comap_of_isPullback_specMap` gives equality of maximal orders: surjectivity of the projection gives one inequality, and the other holds because max-ord I ≤ μ iff the iterated derivative D^μ I is the unit ideal, which commutes with the base-change square. `Hironaka.BMO.ord_comap_of_isPullback_specMap` gives the pointwise equality, comparing each threshold ord ≥ μ through the support of D^(μ−1) [Wlo05, Lemma 2.6.2].

For the reduced assignment `ofTunedClass` on a class with maximum order at most m, `ofTunedClass_maxOrd_lt` transfers terminal order drop from the tuned assignment, using the transform comparison at the mark and the empty sequence below it. `ofTunedClass_commutesWithSmooth` inherits smooth compatibility when the two orders are both at the mark or both below. The additional case, where a nonsurjective smooth pullback drops below the mark, gives an empty erased pullback: an order-m sequence with no empty centers cannot start on an ideal of strictly smaller maximum order (`eq_nil_of_isOrderSeq_of_maxOrd_lt`). Field change preserves the case split, so `ofTunedClass_commutesWithBaseChange` follows from compatibility of tuning and the supplied tuned assignments. The `ofTuned` versions specialize these assertions to `BOClass n m`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
