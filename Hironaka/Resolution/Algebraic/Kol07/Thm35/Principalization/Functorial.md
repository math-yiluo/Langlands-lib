# The principalization sequence commutes with smooth morphisms and with change of fields

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For characteristic-zero triples with pullback data along a smooth map g, `BP_pullback_of_surjective` gives exact pullback compatibility if g is surjective, whereas `BP_pullback_eraseEmpty` deletes empty centers after pullback for arbitrary smooth g. `BP_baseChange` gives exact pullback compatibility over an extension of characteristic-zero fields for triples carrying the base-change data.

The disjoining steps already commute with flat pullback and induce a smooth map of last stages when g is smooth (`Triple.smooth_disjoinedMap`), surjective when g is a flat surjection (`Triple.surjective_disjoinedMap`). The two mark-one tails are compared using the corresponding compatibility for `BMO_m` on the disjoined triples. The equalities then follow by pullback of concatenation and the rules for erasing empty centers; erasing empty centers commutes with pullback along a flat surjection, and for a general smooth g the empty centers are erased once more on both sides.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Principalization/Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
