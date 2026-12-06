# Basic properties of the derivative ideal sheaf

Module `Hironaka.Scheme.IdealSheaf.Derivative.Properties`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme over a field, the derivative operation is extensive and monotone, and `derivativeIter_derivativeIter` adds iteration counts. Thus the derivative filtration is increasing and stays at the unit ideal after it reaches it. For a locally finite type structure map, `ideal_derivativeIter` computes the iterates on affine opens. This reduces `derivative_add` and `derivativeIter_mul_le` to the ring sum and Leibniz rules: the r-fold derivative of a product lies in the sum of products of the i-fold and (r−i)-fold derivatives.

Over a characteristic-zero field on a smooth scheme of fixed relative dimension, `derivativeIter_eq_top_iff_maxOrd_le` says that the μ-fold derivative is the unit ideal exactly when the maximum order is at most μ. The support of this derivative ideal is the locus of order at least μ+1.

For regular coordinates on a regular local ring with a rational algebra structure, `IsLocalRing.RegularCoords.D_adicCompletion_derivative` identifies the coordinate derivative of an extended ideal in the maximal-ideal completion with the extension of the original k-derivative ideal, if the coordinate derivations are k-linear and span the derivations. It combines `D_adicCompletion` (the coordinate derivative commutes with extension to the completion) with `Ideal.derivative_eq_D` (for such coordinates the k-derivative ideal is the coordinate derivative ideal). At a point of the smooth characteristic-zero scheme with algebraic residue field, `exists_regularCoords_D_adicCompletion` supplies such coordinates and applies the comparison to the stalk ideal, using that the stalk of D(I) is the k-derivative of the stalk ideal.

## References

[Kol07, Lemma 74 (1), (2), (5)] and the remark after [Kol07, Definition 73]; [Wlo05, Definition 2.7.1].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
