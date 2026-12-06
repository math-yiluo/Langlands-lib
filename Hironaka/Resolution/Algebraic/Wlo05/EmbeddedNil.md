# A smooth `Y` gives the empty succession: the tools

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedNil`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`bmoOneRun_eq_nil_of_maxOrd_lt_one` and `bmoOneRun_eq_nil_of_eq_top` show that the run of `BMO_1` on a marked triple of mark one is empty when its ideal has maximal order below one, in particular when it is the unit ideal; the proof uses the absence of empty centers and the mark-one order condition. At index zero `take_zero` gives the empty prefix. If a point belongs to the first center, `centerContains_zero_of_mem_support` shows that its reduced closure is contained in that center; when the closure ideal belongs to the tracked set this gives an absorption at zero. `length_bedAux_of_hasAbsorptionAt_zero` then identifies the length with the recursive length after isolation, since the shortest stopping index is zero. The empty-prefix step changes the ideal but keeps the mark. With the unit ideal and no absorption, `length_bedAux_eq_zero_of_eq_top` gives length zero.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedNil.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
