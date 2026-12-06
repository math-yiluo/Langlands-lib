# The centers of the principalization sequence are smooth and have normal crossings with `E`

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Centers`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`disjoinedFamily_collapse_disjoint`: for X smooth over a perfect field k and E a simple normal crossing family, the final birational transforms of two different members of E under the disjoining sequence never meet. It makes the uncollapsed final total transform of E a subdivision of the collapsed family ∑ E^i (`subdivides_collapse`).

For a triple T over k of characteristic zero, `BP_isOrderGeSeq_zero` says that `BP T` is an `IsOrderGeSeq` sequence for the unit ideal at mark 0 with the original boundary E. The disjoining part has smooth centers with simple normal crossings with the total transforms of E (`disjoinSeq_isSmooth`, `disjoinSeq_hasSncWith`); the `BMO_1` part has them for ∑ E^i by the order condition of the functor, and so for the subdivision by `isOrderGeSeq_of_subdivides`; the two are concatenated (`isOrderGeSeq_concat`) and the empty blow-ups erased (`IsOrderGeSeq.eraseEmpty`).

`BP_center_smooth_hasSncWith` reads off clause (1) of [Kol07, Theorem 35]: every center of `BP T` is smooth over k and has simple normal crossings with the total transform of E at its stage. Mark 0 makes the order clause vacuous; nothing here concerns I.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/Centers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
