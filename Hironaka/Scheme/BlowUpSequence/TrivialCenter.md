# The blow-up of a center equal to the unit ideal

Module `Hironaka.Scheme.BlowUpSequence.TrivialCenter`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a center ideal Z equal to the unit ideal, `markedTransform_of_eq_top` identifies the marked transform at any mark with inverse image under the blow-up projection. The identity `totalTransform_of_eq_top` identifies the resulting divisor family with the inverse image of the old family enlarged by an empty component. The proofs substitute the unit ideal for Z: strict transforms along its blow-up are pull-backs and its exceptional divisor is the unit ideal.

The lemma `cons_nil_congr` transports a one-step sequence along equality of center ideals. The two lemmas `strictTransformSeq_last_eq_top_of_eq_nil` and `strictTransformSeq_last_eq_top_of_eq_cons_nil` show that the last strict transform of D is the unit ideal along a sequence equal to the empty one when D is the unit ideal, and along one equal to the one-step sequence with center Z when the strict transform of D along Z is the unit ideal. The proposition that the order-at-least-m locus of the final weak transform misses the final strict-transform support is transported along equality of sequences by `disjoint_cosupp_congr`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/TrivialCenter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
