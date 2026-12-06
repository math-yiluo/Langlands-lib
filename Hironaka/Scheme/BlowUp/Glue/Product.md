# Blowing up a product centre is the iterated blow-up

Module `Hironaka.Scheme.BlowUp.Glue.Product`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`blowUp.isInvertible_comap_of_isInvertible` shows that pulling back an invertible ideal by a blowup projection preserves invertibility. The proof uses chart algebras, where original nonzerodivisors remain nonzerodivisors, rather than flatness of the blowup projection. Thus on the blowup of the pullback of `J` to `Bl_I X`, both `I` and `J` pull back to invertible ideals. `blowUp.isBlowUp_comp` identifies the composite as the blowup along `IJ`; `mulIso` gives the isomorphism over `X` and `eq_mulIso_hom` gives uniqueness of the indicated comparison map.

For `m ≥ 1`, `blowUp.exists_powIso` gives an isomorphism `blowUp (I^m) ≅ blowUp I` over `X`, unique among morphisms over `X`. Writing `I^m = I * I^(m-1)`, the pullback of `I^(m-1)` to `blowUp I` is a power of the invertible exceptional ideal, so its blowup map is an isomorphism, and `mulIso` finishes; uniqueness uses that `I` is invertible on `blowUp (I^m)` because `I * I^(m-1)` is. This does not include the zeroth power.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/Product.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
