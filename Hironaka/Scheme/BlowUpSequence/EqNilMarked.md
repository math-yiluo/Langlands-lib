# A marked sequence of order `≥ m` for an ideal of maximal order `< m` is empty

Module `Hironaka.Scheme.BlowUpSequence.EqNilMarked`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eq_nil_of_isOrderGeSeq_of_maxOrd_lt` says that a marked order-at-least-`m` sequence with no empty centers is empty when the initial maximal order is less than `m`. A first center would have nonempty support, hence a generic point; at that point the sequence condition gives order at least `m`, contradicting the global upper bound. Without the no-empty-center condition the argument cannot exclude an empty first center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/EqNilMarked.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
