# Clauses (1)–(3) of Theorem 36 for the affine resolution of a reduced equidimensional scheme

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36Reduced`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In characteristic zero, let X be a nonempty reduced Noetherian scheme locally of finite type over k, with an admissible embedding `emb` into the ambient of TA and smooth locus smooth of one relative dimension d. The truncation index j of `BR_affine TA emb` is then the first containing index of every irreducible component of X (`firstCenterIndex_eq_componentIndex`, proved in `Hironaka.Resolution.Algebraic.Kol07.Thm36.EqualAbsorbingIndex`). `componentIndex_lt_length` supplies the required center for each component under ambient local dimension at least two at the generic images. It uses invertibility of the principalized ideal and the fact that a component generic point maps to a generic point of the support of the embedding ideal.

`isOpenImmersion_inclusion_firstCenterIndex` identifies the whole strict transform as open in the smooth center at that index. Each component’s transform is open there, and the support of the whole transform is their finite union. This gives `smooth_composite_BR_affine_of_class` for the restricted prefix. `isIso_composite_restrict_smoothLocus_BR_affine_of_class` uses avoidance of a component generic point and smooth localization to show that none of the restricted centers meet the smooth locus. `exists_snc_preimage_singularLocus_BR_affine_of_class` restricts the total exceptional boundary and identifies its support with the preimage of the nonsmooth locus. Smoothness and the boundary conclusion use the codimension bound; the isomorphism over the smooth locus does not.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineTheorem36Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
