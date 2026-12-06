# Simple normal crossings along a set; sub-families

Module `Hironaka.Scheme.Snc.SncOn`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The predicate `DivisorFamily.IsSncOn` requires local SNC parameter witnesses only at points of the given subset. It does not add regularity of the component subschemes. Accordingly, `isSnc_iff_isSncOn_univ` recovers global SNC by combining the local condition on all points with component regularity. The construction `subfamily` restricts to the subtype of indices satisfying a predicate, keeping the inherited order and the corresponding ideals.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/SncOn.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
