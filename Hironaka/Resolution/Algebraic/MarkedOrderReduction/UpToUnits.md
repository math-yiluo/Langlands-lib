# Pull-back of a marked triple up to unit boundary members

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.UpToUnits`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MarkedTriple.IsPullbackOfUpToUnits` requires compatibility of the structure maps, inverse image of the ideal, equality of marks, and an order embedding of the source boundary into the full pulled-back boundary, with only unit ideals omitted. It includes exact pullback and deletion of unit members along the identity. Along a smooth h in characteristic zero, `fullPullback` restores the full boundary without changing the marking, dimension bound, or nonmonomial factor. `nonmonomialPart_eq_comap_of_upToUnits` identifies the factor with the pullback of the old one; pointwise order under smooth pullback gives that the round and separation parameters cannot increase.

`IsPullbackOfUpToUnits.induced_eraseEmpty` propagates the relation to the ends of a sequence S and its erased pullback, assuming the respective order conditions. The comparison map is the last-stage isomorphism for erasure followed by the last-stage pullback lift. Marked transforms commute with the pullback and erasure. For the boundary, the proof composes the embedding from erasure of empty blow-ups with the embedding tracking the unit members already missing at the initial stage.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/UpToUnits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
