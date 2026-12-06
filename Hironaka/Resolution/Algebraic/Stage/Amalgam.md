# The amalgam of a stage's marked functors

Module `Hironaka.Resolution.Algebraic.Stage.Amalgam`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MarkedTriple.AmalgamClass n` consists of triples of dimension at most `n` with positive mark. Given characteristic-zero stage data at every mark, `amalgam` assigns to a triple `T` the sequence of `bmo T.m`, with the order condition and absence of empty centers inherited from that member. Its terminal ideal has maximal order strictly below `T.m` (`amalgam_maxOrd_endTriple_lt`).

`amalgam_commutesWithSmooth`, `amalgam_commutesWithBaseChange`, and `amalgam_indifferentToEmptyMembers` reduce to the corresponding properties of the fixed-mark assignment: pullback and replacement of boundary members preserve the mark, and `seq_congr_mark` identifies equal marks. General smooth pullback erases empty centers; a smooth surjection needs no erasure. `amalgamClass_of_tuningParam` uses positivity of the tuning parameter to admit a tuned triple of the requisite dimension.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Amalgam.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
