# Regular points of a scheme: basic facts

Module `Hironaka.Algebra.RegularSmooth.Regular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If U is an affine open of X containing x and 𝔮 corresponds to x in Γ(U, 𝒪_X), then `Scheme.isRegularAt_iff_isRegularLocalRing_localization` identifies regularity at x with regularity of Γ(U, 𝒪_X)_𝔮. The proof transports regularity along the canonical isomorphism of the stalk with this localization. The global condition `HironakaIsRegular` is equivalent to pointwise regularity (`hironaka_isRegular_iff`), or to an empty singular locus (`isRegular_iff_singularLocus_eq_empty`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Regular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.isRegular_iff` is `AlgebraicGeometry.hironaka_isRegular_iff` here.
- The header comment of the file says where it was copied from and what was changed.
