# Deleting unit members of the boundary: the exceptional family and the positions

Module `Hironaka.Resolution.Algebraic.Kol07.ExceptionalFamilyErasure`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a fixed blow-up sequence and initial families related by `IsTopErasure`, `Hironaka.Sequence.exists_isTopErasure_totalTransformSeq_exceptional` extends the embedding to their final total transforms. It preserves original indices, hits every exceptional index, and sends an index to an original index only if it came from an original index. The inductive step extends the embedding on the old boundary by matching each newly appended exceptional index, distinguishing it from all old indices by injectivity of the original-index map on the tail.

As a result `exists_orderEmbedding_exceptionalFamily` gives a surjective order embedding of the final exceptional subfamilies, with ideals equal at corresponding indices. This deletes empty members of the starting boundary without changing the sequence itself; deletion of empty blow-up steps is a different comparison. See [Kol07, 32 and 34.1].

The file also proves small facts used with it: `strictTransformSeq_top` (the strict transform of the unit ideal is the unit ideal at every stage); `eraseEmpty_cons_nil_eq_nil` (a one-step sequence with centre the unit ideal erases to the empty sequence); `concat_nil_right` and `concat_eq_of_eq_nil` (concatenating the empty sequence changes nothing); and `card_subtype_lt_eq_symm_monoEquivOfFin`, `card_subtype_le_eq_symm_monoEquivOfFin` (in a finite linear order the number of elements < x, resp. ≤ x, is the position of x in the enumeration `monoEquivOfFin`, resp. that position plus one).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ExceptionalFamilyErasure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
