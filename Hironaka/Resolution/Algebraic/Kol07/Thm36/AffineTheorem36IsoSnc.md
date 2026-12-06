# Clauses (2) and (3) of Theorem 36 for the affine resolution of an integral scheme

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36IsoSnc`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an integral scheme closed-embedded over a characteristic-zero field with kernel TA.I and empty boundary in the ambient triple, `isIso_composite_restrict_smoothLocus_BR_affine_of_integral` proves that the restricted resolution is an isomorphism over the original smooth locus. A center of the truncated sequence cannot meet the fiber over the generic point; localization using smooth-surjection compatibility of `BP` transfers avoidance to all smooth points.

With ambient stalk dimension at least two at all generic image points, `exists_snc_preimage_singularLocus_BR_affine_of_integral` proves that the inverse image of the complement of the smooth locus is the support of an SNC family. The first containing center identifies the strict transform as an open subscheme of a smooth center. Restricting the total exceptional family to that subscheme gives the claimed SNC family and support equality. The equality in the statement is of sets, not of specified ideal sheaves.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/AffineTheorem36IsoSnc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
