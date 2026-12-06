# Two coordinate systems on one affine open

Module `Hironaka.Scheme.Smooth.CoordinateSystemPair`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a perfect field, let X be smooth of relative dimension n, p a closed point, and u a family of n elements generating the maximal ideal of the stalk. If replacing its i-th element by v still generates that ideal, `exists_etaleCoordinates_pair` lifts both lists to étale coordinates on one affine neighborhood of p. The sections for the two lists agree at every index other than i, and the prescribed stalk germs are retained.

The proof lifts the n old elements and the new element to sections on a common affine open. Both differential lists are bases in the residue-field fiber. Shrink separately to make the two maps étale, then take a common affine neighborhood inside their intersection. Because the coordinate lists differ by an update already on the first open, restriction retains equality at the other indices.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/CoordinateSystemPair.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
