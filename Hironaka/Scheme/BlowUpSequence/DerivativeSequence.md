# Theorem 76 and Corollary 77 along a smooth blow-up sequence

Module `Hironaka.Scheme.BlowUpSequence.DerivativeSequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth ambient scheme of fixed relative dimension over a characteristic-zero field, let `S` be of marked order at least `m` and `j ≤ m`. `markedTransformSeq_derivativeIter_le` puts the transform of `DʲI` at mark `m − j` inside `Dʲ` of the transform of `I` at mark `m` at every stage. It is proved by induction on `S` from the one-blow-up inclusion `markedTransform_derivativeIter_le` of another file and the monotonicity of the marked recursion in its starting ideal (`markedTransformSeq_mono`); `derivSeq_step` states the one-blow-up step (order bound and inclusion for any `J ⊆ DʲI`) separately. Derivative order bounds together with reversal of order under ideal inclusion give `isOrderGeSeq_derivativeIter`, with exactly the same centers and boundary.

`exceptionalAt_pow_dvd_comap_step_of_leOrdAlong` turns a lower order bound `c` of an ideal `K` along a center of a smooth sequence into divisibility of the pulled-back ideal `π_i^* K` by the `c`-th power of the exceptional ideal. Applied to the derivative sequence it gives `exceptionalAt_pow_dvd_comap_step_derivativeIter` at exponent `m − j`. This supplies exceptional divisibility, not equality of the two derivative transforms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/DerivativeSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
