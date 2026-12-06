# Subdivisions along a set, and the order condition along the cosupport

Module `Hironaka.Resolution.Algebraic.Kol07.SubdividesOn`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`DivisorFamily.SubdividesOn F G s` requires, only at points of s, a pointwise injection from the members of F through the point to members of G with equal stalk ideals. `hasSncWith_of_subdividesOn` transfers the normal-crossings condition with a center supported in s by reusing its regular parameters. `subdividesOn_totalTransformAlong` preserves the condition over the inverse image of s when the distinguished ideal is invertible: corresponding strict-transform stalks are computed by the same saturation and the distinguished members match.

For a scheme smooth of fixed dimension over a characteristic-zero field, `isOrderSeq_of_subdividesOn_cosupp` replaces the boundary G of an order-m sequence for J by F when the subdivision holds on the locus ord(J) ≥ m. Each center lies in the current cosupport, and the cosupport of each weak transform maps into the preceding cosupport. Thus induction needs no subdivision outside this locus.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/SubdividesOn.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
