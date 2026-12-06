# Functoriality of the affine resolution under smooth morphisms of a given relative dimension

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineFunctoriality`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `BRAffine_eq_eraseEmpty_pullback_of_charts` compares the affine resolution sequences of reduced equidimensional schemes X and Y with admissible embeddings and a smooth k-morphism h : Y → X, given a finite nonempty covering family of compatible charts. It identifies `BRAffine k Y` with the restriction of `BRAffine k X` along h after erasing empty centers.

The proof forms the coproduct of the charts and compares its two admissible ambient embeddings, one over the ambient of X and one over the ambient of Y. Its map to Y is a flat surjection, so erasure can be moved across this pullback. The chart restrictions then determine equality on Y. `BRAffine_eq_eraseEmpty_pullback_of_smooth` supplies the charts when h has fixed smooth relative dimension, by existence at each point and quasi-compactness of Y; the empty case has both erased sequences empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
