# The marked transform of a sum of powers along a sequence of its own order

Module `Hironaka.Resolution.Algebraic.Kol07.MarkedSupPow`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.markedTransform_pow_sup_pow` compares the marked transform of Aᵐ + Bˢ at mark ms with the sum of the mth power of the transform of A at mark s and the sth power of the transform of B at mark m. For one blow-up it requires the exceptional powers at the individual marks to divide the pulled-back ideals; pulling back the sum and factoring out the common exceptional power proves the formula.

On a scheme smooth of fixed relative dimension over a characteristic-zero field, for positive m and s, `weakTransformSeq_pow_sup_pow` gives this identity at every stage of an exact-order ms sequence for Aᵐ + Bˢ, with the weak transform on the left and marked transforms on the right. Each centre's order bound implies the separate bounds s and m, providing the divisibilities for the one-step identity; exact order identifies the weak and marked transforms for the sum. `isOrderGeSeq_of_isOrderSeq_pow_sup_pow_left` and `isOrderGeSeq_of_isOrderSeq_pow_sup_pow_right` show that the same sequence is admissible for the two marked ideals. Their conclusions are lower bounds on the orders, not equalities. See [Kol07, 111, Step 2].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/MarkedSupPow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
