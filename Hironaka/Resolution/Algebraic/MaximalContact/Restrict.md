# Maximal contact under restriction to open subschemes

Module `Hironaka.Resolution.Algebraic.MaximalContact.Restrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For X smooth of fixed relative dimension over a field, `MC_comap_of_smooth` commutes the maximal-contact ideal with smooth inverse image by applying smooth compatibility of all iterated derivative ideals. `IsMaximalContact.comap` thus preserves static maximal contact under smooth pullback. Conversely, `isMaximalContact_iff_forall_opens` tests the inclusion defining contact on any open cover: each restricted contact ideal is the inverse image of the global one, and inclusion descends along the cover.

`IsSmoothDivisor.comap_of_isOpenImmersion` separately proves that a smooth divisor restricts to a smooth divisor on an open subscheme. The restricted zero subscheme is open in the original one, preserving regularity, and the local ring isomorphisms preserve the order-one condition of its defining generator.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
