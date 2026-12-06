# The maximal order is antitone in the ideal sheaf

Module `Hironaka.Scheme.IdealSheaf.Order.MaxOrdAnti`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For ideal sheaves I ≤ J, the order of J is at most that of I at every point. The lemma `maxOrdAlong_anti` takes the supremum over any subset Z to give the corresponding inequality for the maximal orders along Z. The lemma `maxOrd_anti` gives the global inequality. Neither statement requires the order to be finite or the supremum to be attained.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/MaxOrdAnti.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
