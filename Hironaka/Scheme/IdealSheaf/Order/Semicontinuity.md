# Upper semicontinuity of the order function

Module `Hironaka.Scheme.IdealSheaf.Order.Semicontinuity`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A scheme locally of finite type over a field is locally Noetherian by the affine cover by spectra of finite type algebras (`Scheme.Hom.isLocallyNoetherian_of_field`). In that case the order is infinite exactly at zero stalk ideals.

For a scheme smooth of fixed relative dimension over a characteristic-zero field, `setOf_le_ord_eq_support_derivativeIter` identifies the order-at-least-m locus, for m ≥ 1, with the support of the (m−1)-fold derivative ideal. It follows that each finite superlevel set is closed, including the whole scheme when m = 0. The infinite superlevel set is their intersection. These closed superlevel sets prove `upperSemicontinuous_ord` for the extended-natural-valued order function.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Semicontinuity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
