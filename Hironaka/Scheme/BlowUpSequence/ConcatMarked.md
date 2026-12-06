# Concatenation of blow-up sequences: the marked order condition and the end data

Module `Hironaka.Scheme.BlowUpSequence.ConcatMarked`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isOrderGeSeq_concat` concatenates a marked order-at-least-`m` sequence with one starting from its terminal controlled transform and total boundary family, at the same mark and over the composite structure morphism. Induction on the first sequence preserves its first center's admissibility and applies the induction hypothesis to the transformed data on the tail. `markedEnd_concat_iff` compares any predicate on the terminal ideal and boundary, polymorphic in the ambient scheme, with the same predicate evaluated by taking the two terminal transforms in succession. This form avoids having to transport a particular predicate across a choice of presentation of the last stage.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ConcatMarked.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
