# Two general lemmas for Definition 66

Module `Hironaka.Resolution.Algebraic.Kol07.Remark33Warning63`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`hasSncWith_empty_of_smooth` says that the empty boundary has simple normal crossings with a center Z when both the ambient scheme and Z are smooth over the field. Adapted regular parameters at a point of Z generate the center ideal by a subset; there are no boundary parameters to match.

`leOrdAlong_one_of_le` says that I ⊆ Z as ideals implies ord(I) ≥ 1 at each generic point of the center defined by Z. The support inclusion is reversed, so every such point lies in the support of I. The result is a lower bound, not an assertion of exact order one.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Remark33Warning63.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
