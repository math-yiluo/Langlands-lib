# The geometric Step 3 does not depend on the enumeration of the components

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.EnumerationIndep`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`ofDivisorFamily_congr_of_forall` says that the piece family formed with a fixed enumeration depends only on the exponent function at the boundary generic points. When the enumeration changes, `relabel` sends a position in the second enumeration to the position of the same component in the first. The underlying closed pieces, exponents and divisor labels are unchanged at corresponding positions.

`refinesAlong_id_ofDivisorFamily` views the second enumeration as a refinement of the first along the identity of X: each piece has exactly one corresponding piece and their closed sets agree. Consequently `realize_ofDivisorFamily_indep` gives exact equality of the realized sequences for both enumerations, for X smooth and quasi-compact over a characteristic-zero field, of relative dimension at most n, with simple-normal-crossings boundary, the same label order e and both families valid. The proof uses surjective pullback compatibility for the identity. This does not change the ordering of the divisor labels.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/EnumerationIndep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
