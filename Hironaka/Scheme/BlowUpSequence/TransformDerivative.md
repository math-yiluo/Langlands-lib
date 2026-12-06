# Theorem 76 for a single smooth blow-up: the birational transform of derivatives

Module `Hironaka.Scheme.BlowUpSequence.TransformDerivative`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an isomorphism of k-algebras, `Derivation.congrRingEquiv` transports a derivation by conjugation and `Ideal.derivative_map_ringEquiv` identifies the transported derivative ideal with the derivative ideal of the transported ideal.

Let X be smooth of fixed relative dimension over a characteristic-zero field, and let Z be a smooth center. If I has order at least m at the generic points of Z, then its j-fold derivative has order at least m−j for j ≤ m (`leOrdAlong_derivativeIter`). In particular the (m−j)-th exceptional power divides its total transform (`exceptionalDivisor_pow_dvd_comap_derivativeIter`).

The inclusion `markedTransform_derivativeIter_le` bounds the marked transform of the j-fold derivative, at mark m−j, by the j-fold derivative of the transform at mark m. For one differentiation, the proof checks stalks: off the center it transports the derivative ideal along the projection isomorphism; over the center it uses a regular-parameter blow-up chart, localizes its derivative inclusion and cancels a nonzero power of the exceptional generator. The general result iterates this one-step argument with the order bound and monotonicity. The comparison is inclusion, not equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/TransformDerivative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
