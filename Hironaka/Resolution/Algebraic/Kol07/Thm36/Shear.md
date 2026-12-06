# The shears of affine space are automorphisms

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Shear`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`polynomialMap_comp` computes composition of polynomial maps by substitution in coordinate rings, and `polynomialMap_X` gives the identity from the tuple of coordinate variables. For the map `shearY v` adding v(x) to the y-block while fixing the x-block, `shearY_comp_shearY_neg` gives cancellation with `shearY (-v)`; the analogous `shearX_comp_shearX_neg` holds for the other block. Substitution fixes the polynomials in the unchanged block, so the added and subtracted terms cancel at each coordinate. Applying the cancellation also to the negative tuple proves both inverse identities and gives `isIso_shearY` and `isIso_shearX`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Shear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
