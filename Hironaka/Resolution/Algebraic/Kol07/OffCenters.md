# The total exceptional locus and the points off the centers

Module `Hironaka.Resolution.Algebraic.Kol07.OffCenters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a locally Noetherian scheme, `mem_support_totalTransform_iff` identifies the support after one blow-up with the inverse image of the union of the original boundary support and the center. `mem_support_totalTransformSeq_iff` iterates this: a point at stage i lies in the transformed boundary exactly if it lies over the original boundary or its image at some stage m < i is in the center at m.

For a point over no earlier center, `isIso_stalkMap_stageMap_of_forall_notMem` gives an isomorphism of local rings, and `stalkIdeal_strictTransformSeq_of_forall_notMem` identifies the stalk of the strict transform of any ideal J with the image of the original ideal stalk under that isomorphism. The joint inductive proof composes the stalk isomorphisms off each center and uses the agreement of one-step strict and ordinary pullback there. Avoidance of the original boundary is not required for the stalk conclusions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/OffCenters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
