# Reduced equidimensional schemes

Module `Hironaka.Scheme.ReducedEquidimensional`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The predicate `Scheme.IsReducedEquidimensional` requires reducedness and the existence of a single smooth relative dimension for the smooth locus over the field. The lemmas `isReduced` and `exists_smoothOfRelativeDimension` give these two clauses directly. It is a condition on the smooth locus rather than a dimension test at every point, and does not require irreducible components to be disjoint.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ReducedEquidimensional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
