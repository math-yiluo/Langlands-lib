# The isomorphism locus of a blow-up sequence

Module `Hironaka.Resolution.Algebraic.Kol07.IsoLocus`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On any scheme, `Hironaka.Sequence.stalkIdeal_markedTransform_congr` and `stalkIdeal_markedTransformSeq_congr` show that the stalk of a marked transform at a point depends only on the stalk of the starting ideal at its image (the colon is by an invertible ideal, so it is read stalkwise), and `ord_markedTransform_of_notMem` shows that off the exceptional divisor the order of a marked transform is the order at the image.

For a blow-up sequence on any scheme and any subset C of the initial space, `isIso_over_of_centers_disjoint` assumes each centre avoids the inverse image of C. At every point over C and every stage, the map on local rings is an isomorphism and the marked transform stalk equals the pullback stalk. The proof inducts using the stalk isomorphism off one centre and the unit exceptional ideal there. `ord_markedTransformSeq_eq_of_disjoint` then identifies the marked order at such a point with the order at its original image. This result is about stalks and does not require C to be open.

Conversely, for a scheme smooth of fixed relative dimension over a characteristic-zero field and a smooth sequence of order at least m, `center_disjoint_of_isOrderGeSeq_of_lt` proves that all centres avoid the inverse images of any set where the original order is less than m. Extend the centre inequality from generic points to the whole centre; then transport the strict upper bound along the first blow-up, where there is no exceptional factor over the given set, and induct. See [Kol07, Definition 66].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/IsoLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
