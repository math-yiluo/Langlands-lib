# The appended member of a divisor family is its last member

Module `Hironaka.Resolution.Algebraic.Kol07.AppendLast`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.nth_append_last` identifies the member appended to an ordered divisor family E at the zero-based position equal to the cardinality of the original index set. `card_lex_punit` counts the lexicographic sum with a singleton, and `monoEquivOfFin_lex_top` shows that, when the right summand has a top, the increasing enumeration of a lexicographic sum sends the last position to the greatest element; for a singleton right summand this gives that position `card α` is the `inr` (`monoEquivOfFin_lex_inr_last`). `card_lt_card_ι_append` records that appending adds one index. Accordingly the distinguished appended divisor has the last position, rather than the first position used for H in [Kol07, 104, Step 2.2].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/AppendLast.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
