# Kollár's resolution functor on reduced equidimensional schemes

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.BR`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `BRAffine` is the embedding-independent sequence `BR_affine'` with empty centers removed. `BRAffine_eq_eraseEmpty_BR_affine` computes it from any admissible pair. It is already fixed by `eraseEmpty`, and it is the empty sequence on an empty scheme.

For X quasi-compact and locally of finite type over k, `BRDescends` asks for a sequence whose pullback to the coproduct of a finite affine cover is the affine sequence on that coproduct. `BR` chooses such a sequence for a reduced equidimensional X and erases empty centers. The definition returns `nil` outside the class or if descent fails; existence of descent is proved separately.

`BR_pullback_affineCoverDesc_of_descends` gives the defining pullback equality because the cover is a flat surjection. `BR_eq_eraseEmpty_of_pullback_eq` compares any other descending sequence by restriction to the open cover; on an empty cover it uses equality of lengths on the empty scheme. `BR` is also fixed by `eraseEmpty` (`eraseEmpty_BR`) and is `nil` on an empty scheme (`BR_empty`). `BRFunctor` packages `BR k` as a `ResolutionAssignment k`.

The class `IsReducedEquidimensional k X` is this library's: X reduced with smooth locus smooth over k of one relative dimension; its irreducible components may meet.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/BR.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
