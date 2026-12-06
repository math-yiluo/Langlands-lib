# Invertible ideal sheaves: locality and stability

Module `Hironaka.Scheme.BlowUp.InvertibleSheaf`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

At the ring level, `Ideal.IsInvertible.map_ringEquiv` and `Ideal.IsInvertible.map_of_isLocalization_away` transport invertibility of ideals along ring isomorphisms and to localizations away from an element. `isInvertible_iff_forall_ideal` identifies `HironakaIsInvertible` of an ideal sheaf with invertibility of the section ideal on every affine open. `isInvertible_iff_of_iSup_eq_top` allows a covering family instead. The bridge is the description of basic-open sections by principal localization and transfer of regular generators through the affine ring isomorphisms. For the converse to a given affine localization condition, one refines the neighborhood of each point to an affine basic open with the required regular generator.

`hironaka_isInvertible_top` gives the unit case. `HironakaIsInvertible.mul` refines the two generator neighborhoods and multiplies their nonzerodivisors. `HironakaIsInvertible.comap_of_isOpenImmersion` restricts to affines carried isomorphically onto their images to preserve invertibility. It does not assert preservation under arbitrary pullback.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/InvertibleSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.ideal` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.ideal` here; `AlgebraicGeometry.Scheme.IdealSheafData.isInvertible_top` is `AlgebraicGeometry.Scheme.IdealSheafData.hironaka_isInvertible_top` here; `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.mul` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.mul` here; `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.comap_of_isOpenImmersion` here.
- The header comment of the file says where it was copied from and what was changed.
