# Étale pairs in the image form and their disjoint unions

Module `Hironaka.Scheme.Smooth.EtaleCover`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

An `EtaleImagePair` consists of two étale maps from a common scheme to X whose images each contain the specified subset S. The theorem `subset_range_sigmaDesc_of_subset_iUnion` turns coverage by individual images into coverage by the coproduct map, by using the injection of the summand that contains a preimage. The construction `EtaleImagePair.sigma` applies this to both families on the same coproduct. The coproduct maps are étale by checking on the open cover by the summands. The containment conditions on the two images do not say that the two maps agree.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
