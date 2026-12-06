# Theorem 100, the direction `⟹`: the transform of the tuning ideal under one blow-up

Module `Hironaka.Resolution.Algebraic.Tuning.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blowup with exceptional ideal `F`, `markedTransform_mul` and `markedTransform_finset_prod` turn products into products of controlled transforms when each pulled-back factor is divisible by the corresponding power of `F`; the product mark is the sum of those marks. `markedTransform_iSup_eq` treats sums when the same power divides each summand. The proof uses invertibility of `F` to identify each colon with exact division under the divisibility hypotheses.

On a scheme smooth of fixed relative dimension over a characteristic-zero field, `markedTransform_W_le` assumes a smooth center along which `I` has order at least `m`. A generating product of weight `w ≥ s` is divisible after pullback by `F^w`, since the `j`-th derivative factor has exceptional divisibility at mark `m − j`. Compare its transform at `s` to the one at `w`, use the product rule, and apply the derivative transform estimate to every factor. Summing gives the inclusion of the transformed coefficient ideal in the coefficient ideal of the transformed `I`, not the reverse inclusion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
