# Theorem 97: the marked datum carried along the induction

Module `Hironaka.Resolution.Algebraic.MaximalContact.Theorem97Setup`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.IsMarkedOneSeq C M` requires the mark-one transform of M at every stage before a blow-up to be contained in the center ideal there. It is an ideal containment condition, not a smoothness assertion. `isMarkedOneSeq_cons_iff` reads it recursively as M contained in the first center ideal and the same condition on the tail for the mark-one transform of M. `centersInRange_cons_iff` similarly separates coverage of the first center by the original map from coverage of the later centers by the first blow-up lift.

`AgreeOn.mono` passes equality of two maps on the closed subscheme defined by M to the subscheme defined by J when M ⊆ J. The latter closed immersion factors through the former.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Theorem97Setup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
