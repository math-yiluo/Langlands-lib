# The principalization sequence: unfolding, the empty blow-up convention, the empty boundary

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BP_eq` unfolds the principalization sequence of a characteristic-zero triple, and `BP_noEmptyCenters` says that `BP T` has no empty center, since the definition erases them. `eqToHom_comp_composite_of_eq_nil` identifies the composite of a sequence equal to `nil` with the identity after transporting the last scheme.

`BP_of_isEmpty` identifies principalization with `BMO_m` at mark 1 on the original triple when the boundary index type is empty. There are no disjoining steps, but the collapsed boundary has one unit member from an empty product. The proof removes this member using invariance of marked order reduction under insertion of unit members, moves the `BMO_1` part across the `eqToHom` isomorphism X ≅ X' by the commutation of `BMO_1` with smooth surjections (`dimFreeBMO_commutesWithSmooth`), and uses that the marked output already has no empty centers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
