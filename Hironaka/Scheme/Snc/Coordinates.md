# Local coordinates at a point

Module `Hironaka.Scheme.Snc.Coordinates`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A regular local ring has a parameter system indexed by its dimension (`exists_fin_span_eq_maximalIdeal`), obtained from a minimal finite generating set of the maximal ideal. In such a system, each parameter lies in the maximal ideal but not in its square, and distinct parameters generate distinct principal ideals. Both facts follow by passing to their linearly independent cotangent classes.

For a smooth scheme over a field, `exists_fin_span_eq_maximalIdeal_stalk` applies the ring theorem at every point using regularity of the stalk. The number of parameters is the dimension of that stalk.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/Coordinates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
