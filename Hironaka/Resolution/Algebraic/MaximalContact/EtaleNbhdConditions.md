# From (91.1)–(91.4) at the completion to (1′)–(4′) on a neighbourhood

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleNbhdConditions`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For X smooth over a field, `exists_opens_conditions_of_formalAutomorphism` starts with a pointed étale pair whose two maps on completed local rings are bijective. Assume the inverse of the pair's formal automorphism sends the completed H′ ideal to H, preserves the completed I and all boundary ideals, and differs from the identity by elements of the completed maximal-contact ideal. Then on one open about the lifted point the two maps identify the pullbacks of H with H′, of I with I, and of each boundary ideal with itself. They also agree on the closed subscheme cut out by the pulled-back maximal-contact ideal.

The ideal equations become equations of completed ideals at the lifted point by composing the completed maps. They descend to stalks by faithful flatness and then to opens. The difference condition gives agreement after shrinking by the equalizer argument on the closed subscheme. Restriction to the finite intersection preserves all the conditions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleNbhdConditions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
