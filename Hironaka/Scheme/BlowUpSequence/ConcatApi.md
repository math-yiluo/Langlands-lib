# Composites, transforms and order conditions along a concatenation

Module `Hironaka.Scheme.BlowUpSequence.ConcatApi`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`last_concat` identifies the last stage of a concatenation with the last stage of its second sequence. `composite_concat` identifies the structural morphism with the second composite followed by the first, preceded by the equality-induced morphism `eqToHom (last_concat S T)`. `weakTransformSeq_concat_last` and `boundarySeq_concat_last` compute their terminal values by applying the first sequence and then the second, pulling the result back along that same equality-induced morphism.

`forall_center_concat` carries any property verified for all centers of both sequences to their concatenation. `isOrderSeq_concat` concatenates exact-order sequences with the same order, provided the second sequence starts from the terminal weak transform and the terminal total boundary family of the first. Induction keeps the first center and uses the one-step recursion on the tail. `boundarySeq` in the terminal equality is the reduced boundary ideal, not the ordered boundary family used in the admissibility condition.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ConcatApi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
