# The logarithmic version of Theorem 76 along a blow-up sequence

Module `Hironaka.Scheme.BlowUpSequence.LogDerivativeSequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a smooth fixed-dimensional ambient scheme over a characteristic-zero field, let `B` be a marked sequence of order at least `m`, and let `S` be any closed subscheme given by its ideal. For `j ≤ m`, `markedTransformSeq_logDerivativeIter_le` puts the controlled transform of the `j`-fold logarithmic derivative ideal at mark `m − j` inside the logarithmic derivative of the controlled transform of `I` at mark `m`. On the right the logarithmic condition is with respect to the strict transform of `S` at that stage. The proof iterates the one-blowup inclusion by monotonicity. `exceptionalAt_pow_dvd_comap_step_logDerivativeIter` gives the needed divisibility at each step by comparison with ordinary derivatives.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/LogDerivativeSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
