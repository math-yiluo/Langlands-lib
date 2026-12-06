# The principalization sequence is an isomorphism over `X ∖ (cosupp I ∪ Sing E)`

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero triple, `BP_isIso_restrict` shows that the principalization composite is an isomorphism over the complement of cosupp I ∪ Sing E, where cosupp I is the zero locus `T.I.support` and Sing E is the locus of points on at least two members of E. Disjoining centers lie over the pairwise intersections. At the start of the mark-one tail the ideal is the pullback of I, which has order zero over the stated open; the order condition keeps all subsequent centers away from it. The isomorphisms for the two restricted composites persist under concatenation and erasing empty centers. Clause (3) of [Kol07, Theorem 35] as printed has X ∖ cosupp I; the file proves it only with Sing E also excluded, since the disjoining blow-ups have centers over Sing E.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/IsoLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
