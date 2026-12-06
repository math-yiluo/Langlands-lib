# Theorem 80 (1): a smooth static hypersurface of maximal contact is dynamic

Module `Hironaka.Resolution.Algebraic.MaximalContact.Sequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth ambient of fixed relative dimension over a characteristic-zero field, `IsOrderSeq.isOrderGeSeq_MC` regards an exact-order-m sequence for I, with m ≥ 1, as an order-≥1 sequence for the maximal-contact derivative ideal with mark one. This follows from the derivative transform inequality at derivative depth m − 1.

`IsOrderGeSeq.strictTransformSeq_le_and_isSmoothDivisor` tracks a smooth divisor H whose ideal is contained in an ideal J of mark one along such a sequence. At each step the transformed J has order at least one along the center, so H does too. The center is smooth and reduced, making this scheme-theoretic containment. The strict transform of H is again smooth and is its mark-one transform, so the ideal inclusion propagates. For J equal to the contact ideal, `IsOrderSeq.strictTransformSeq_le_center_of_le_MC` contains every center in the current strict transform. `IsOrderSeq.isMaximalContact_strictTransformSeq` additionally gives static contact for each weak transform of I. `isDynamicMaximalContact_of_isMaximalContact` applies the same argument on all opens with empty boundary; this is [Kol07, Theorem 80 (1)]. Its hypotheses max-ord I = m and I|_H nonzero everywhere are kept as in Kollár's statement but are not used by the proof.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Sequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
