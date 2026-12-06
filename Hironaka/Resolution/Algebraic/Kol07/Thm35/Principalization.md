# The principalization functor `BP` on triples

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a triple T = (X, I, E) over a field k of characteristic zero, `BP T` is the disjoining sequence π : X' → X of E followed by `BMO_m 1 k` (the order reduction functor at mark 1) on the marked triple (X', π^* I, 1, ∑ E^i), that is, on `disjoinedTriple T`, whose ambient scheme is the last stage of the disjoining sequence, whose ideal is the inverse image of I and whose boundary is the collapsed final family. The two sequences are concatenated and the empty blow-ups are erased (`eraseEmpty`). `disjoinSeq_of_isEmpty`: when the index type of E is empty, the disjoining sequence is the empty sequence, since its recursion `disjoinSeqAux` runs on the number of members, here zero. The file only defines `BP`; the clauses of [Kol07, Theorem 35] for it are proved in other modules.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
