# The descent of the resolution functor and its functoriality under smooth morphisms

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.BRDescent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a separated, quasi-compact, locally finite type scheme in the reduced equidimensional class over a characteristic-zero field, `brDescends_of_isReducedEquidimensional` descends the affine sequence from the finite affine-cover coproduct. The two projections from its kernel pair are smooth surjections of relative dimension zero, so affine compatibility gives equal sequence pullbacks. Gluing along the open summands supplies the descending sequence. `BR_pullback_affineCoverDesc` records the resulting equality, and `BR_eq_BRAffine_of_isAffine` uses its uniqueness to show `BR k X = BRAffine k X` for an affine member, and `BR_eq_BR_affine'_of_integral` reads this for an integral affine X as `BR k X = (BR_affine' k X).eraseEmpty`. Both use `BRAffine_eq_pullback_of_smooth_surjective`, exact pullback of `BRAffine` along a smooth surjection of fixed relative dimension between affine members.

For a smooth map between members of the class of a specified relative dimension, `BR_eq_eraseEmpty_pullback_of_smooth` compares the two sides after pulling back to the affine-cover coproduct of the source. The comparison there uses affine pullback compatibility, preimages of cover pieces and descent. Injectivity along the flat surjective cover gives the desired equality on the source. `BR_eq_pullback_of_smooth_surjective` drops the deletion on the right when h is surjective, since erasing empty centers commutes with pullback along a flat surjection and `BR` has no empty center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/BRDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
