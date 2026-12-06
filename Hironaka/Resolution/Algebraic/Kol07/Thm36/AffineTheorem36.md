# Clause (1) of Theorem 36 for the affine resolution

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero ambient triple TA, `BP_isSmooth` and `isInvertible_comap_composite_BP` record that its principalization has smooth centers and makes the pullback of the ideal invertible. For an integral closed immersion with kernel equal to TA.I and ambient stalk dimension at least two at the generic image point, `exists_centerContains_BP_affine` then gives a center containing the strict transform. This existence uses invertibility alone, although the theorem retains the empty-boundary hypothesis. The first such center is in range, no earlier center contains the strict transform, and `length_BR_affine_of_integral` counts exactly the preceding steps.

Under the same hypotheses, with emb over k and the boundary of TA empty, `smooth_composite_BR_affine_of_integral` proves that the end result of `BR_affine TA emb` is smooth over k (clause (1) of [Kol07, Theorem 36] for the affine resolution). The containing center is smooth, lies over the original ideal support, and the strict transform identifies with an open subscheme of it. `ker_pullbackStageHom_last_BR_affine'` identifies the kernel of the last-stage immersion with the strict-transform ideal of the ambient prefix.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineTheorem36.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
