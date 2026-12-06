# The dictionary between Hironaka's boundaries and Kollár's divisor families: the definitions

Module `Hironaka.Scheme.Snc.Dictionary`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A closed subset of a Noetherian quasi-sober T₀ space has finitely many generic points (`Closeds.genericPoints_finite`). The proof decomposes it into finitely many closed irreducible pieces, and a maximal irreducible closure must equal one of those pieces. The result supplies the `Finite` instance for the generic-point index set that `componentFamily` requires.

The `componentFamily` of an ideal sheaf E has one component per generic point of its support, given by the vanishing ideal of that point's closure. It uses a chosen linear order on the finite index set and forgets any multiplicities of E. Conversely `unionIdeal` of a divisor family is the reduced vanishing ideal of the union of its supports.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/Dictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
