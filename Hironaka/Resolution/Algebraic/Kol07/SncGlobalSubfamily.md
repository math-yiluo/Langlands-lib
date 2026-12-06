# The exceptional sub-family with the transform of a hypersurface is snc everywhere

Module `Hironaka.Resolution.Algebraic.Kol07.SncGlobalSubfamily`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.exceptionalFamily` selects the members of the final transformed boundary whose indices do not come from the original boundary. In characteristic zero, `isSncOn_univ_subfamily_append_of_forall_le_center` considers an order-m sequence on a scheme smooth of fixed relative dimension and a divisor H with smooth strict transforms, containing every center at its corresponding stage. If a chosen subfamily of the original boundary together with H is simple normal crossings everywhere, the same is true at the end for the strict transform of H, the transforms of the chosen members, and all exceptional members.

The induction appends the strict transform of H and the new exceptional member at each step, using regular parameters on the exceptional locus and the blow-up isomorphism off it. `isSnc_exceptionalFamily_append` starts with an empty selection of original members and uses the initial SNC boundary to obtain smoothness of the final exceptional members. It does not assert that the strict transform of H is SNC together with all the original boundary transforms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/SncGlobalSubfamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
