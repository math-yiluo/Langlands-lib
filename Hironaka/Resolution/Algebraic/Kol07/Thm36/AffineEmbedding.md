# Embedding an affine scheme in affine space with ambient dimension at least two

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`padProj` maps the polynomial algebra in n + 2 variables onto the algebra in n variables by setting the last two coordinates to zero. `dropLast` kills only the final variable. `two_le_height_of_ker_padProj_le` bounds the height of any prime containing the padding kernel by the strict prime chain (0) ⊊ ker(dropLast) ⊊ ker(padProj).

`exists_affineEmbedding_aux` uses a polynomial presentation of global functions on an affine scheme locally of finite type over a field k, composes the presentation with `padProj`, and takes spectra. The result is a closed immersion over k into affine space. Every image prime contains the padding kernel, and the dimension of the ambient stalk equals its height. `exists_affineEmbedding` states the resulting lower bound of two only at the images of the generic points, the form used in the resolution argument.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
