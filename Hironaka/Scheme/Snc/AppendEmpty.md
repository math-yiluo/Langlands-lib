# Appending an empty member to a simple normal crossing family

Module `Hironaka.Scheme.Snc.AppendEmpty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The unit ideal defines the empty closed subscheme and has bottom support (`support_top_eq_bot`). For an SNC divisor family, `isSnc_append_top` says that adjoining this ideal as an extra component preserves the SNC property. The added subscheme is regular vacuously, and no point lies on it, so the original regular parameters and index injection serve at every point after reindexing the old components.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/AppendEmpty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
