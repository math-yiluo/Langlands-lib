# An snc support is Zariski-local

Module `Hironaka.Resolution.Algebraic.Snc.SncLocal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exists_snc_of_openCover` treats a set S on a Noetherian scheme Y. If each member of an open cover carries an SNC family with support the inverse image of S, then S is the support of an SNC family on Y. The conclusion concerns the support, not a gluing of the given ordered families or their multiplicities.

Closedness of S is local on the cover. The global family uses the reduced ideals of the irreducible components of that closed set. For each such component through a point of a chart, `exists_stalkIdeal_vanishingIdeal_closure_eq` identifies its stalk with that of a suitable member of the chart family, using the behavior of point closures under open restriction and regularity of the local member. The transported stalk quotients give regularity of the global members, and the transported adapted parameters generate all the minimal primes of the boundary stalk, giving the global SNC condition.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/SncLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
