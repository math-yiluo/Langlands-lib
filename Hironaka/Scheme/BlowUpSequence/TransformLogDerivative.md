# The logarithmic version of Theorem 76 for one smooth blow-up

Module `Hironaka.Scheme.BlowUpSequence.TransformLogDerivative`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a k-algebra isomorphism, `Ideal.logDerivative_map_ringEquiv` transports the logarithmic derivative ideal by conjugation of derivations, taking the logarithmic ideal to its image as well.

Let X be smooth of fixed relative dimension over a characteristic-zero field and Z a smooth center. If the order of I is at least m at the generic points of Z and j ≤ m, `markedTransform_logDerivativeIter_le` bounds the marked transform of the j-fold logarithmic derivative of I along S, at mark m−j, by the j-fold logarithmic derivative of the marked transform of I along the strict transform of S. No containment of Z in V(S) is assumed. The statement is a one-blow-up inclusion.

For one differentiation (`markedTransform_logDerivative_le`), the proof compares stalks off the center by the projection isomorphism. Over the center it uses adapted blow-up charts, writes the strict transform as saturation by the exceptional generator, and localizes the ring-level comparison before canceling its exceptional power. The iteration uses the lowered order bound and monotonicity of the logarithmic derivative ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/TransformLogDerivative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
