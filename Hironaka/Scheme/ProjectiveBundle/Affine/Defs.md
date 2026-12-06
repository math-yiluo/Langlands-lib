# The projective bundle of a module

Module `Hironaka.Scheme.ProjectiveBundle.Affine.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The scheme `affineProjectiveBundle` of an R-module M is Proj of its graded symmetric algebra. The morphism `affineProjectiveBundle.π` goes to Spec R via the identification of R with the degree-zero subring.

For φ : R → S and a φ-semilinear map f : M → N whose image spans N over S, `affineProjectiveBundle.map` is the morphism P(N) → P(M) induced contravariantly by the graded map of symmetric algebras. To define it everywhere on Proj, `irrelevant_le_map_gradedMap` checks that the image of the irrelevant ideal generates an ideal containing the target irrelevant ideal. The proof reduces to the degree-one generators using the spanning hypothesis. The construction does not require freeness or finite generation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Affine/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
