# Remark 67: passing between the marked and the unmarked versions

Module `Hironaka.Scheme.BlowUpSequence.Remark67`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of fixed relative dimension over a characteristic-zero field. If an ideal I has maximum order at most m and order at least m at the generic points of a smooth center, then `maxOrd_markedTransform_le` bounds the maximum order of its marked transform by m. Since the order at a point is at most the maximum order, the order along the center is then exactly m (`ordAlongEq_of_leOrdAlong_of_maxOrd_le`). The nonempty-center case forces the original maximum to equal m and applies the one-step bound of [Kol07, Lemma 61] at maximum order; when the center is empty, no point lies over it, so the order of the transform at each point is at most the order of I at its image.

The result iterates along a sequence of order at least m in `maxOrd_markedTransformSeq_le`. The center order is then exactly m at every stage, so the marked transform with mark m agrees at each stage with the weak transform (`markedTransformSeq_eq_weakTransformSeq_of_maxOrd_le`); `IsOrderGeSeq.maxOrd_le`, `IsOrderGeSeq.ordAlongEq` and `IsOrderGeSeq.markedTransformSeq_eq_weakTransformSeq` are the forms with max-ord I = m. For a sequence already of exact order m, `IsOrderSeq.markedTransformSeq_eq_weakTransformSeq` also gives stagewise agreement, using the exact-order hypothesis directly. Consequently `isOrderGeSeq_iff_isOrderSeq` identifies the two sequence predicates when the initial maximum order equals m. The generic-point order condition is vacuous on an empty center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Remark67.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
