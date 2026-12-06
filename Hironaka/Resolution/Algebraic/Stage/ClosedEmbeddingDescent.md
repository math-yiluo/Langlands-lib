# The empty boundary family on a smooth scheme

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingDescent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Stage.isSnc_of_isEmpty` gives the simple normal crossings condition for a divisor family on a smooth scheme over a field if its index type is empty. It applies `AlgebraicGeometry.isSnc_of_isEmpty` with the given smooth structure morphism. Empty here means no indexed divisors, not a family of nonempty length whose members have empty support.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
