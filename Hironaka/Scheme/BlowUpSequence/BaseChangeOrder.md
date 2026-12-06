# The order along a center under a field extension

Module `Hironaka.Scheme.BlowUpSequence.BaseChangeOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

At a generic point of a smooth center in a smooth scheme over a field, `stalkIdeal_eq_maximalIdeal_of_mem_genericPoints` identifies the center's stalk ideal with the maximal ideal: its quotient is the field at the generic point of a regular closed subscheme. `ord_comap_of_flat_of_stalkIdeal_eq` shows order equality when these maximal ideals correspond by extension. One direction is containment under extension, the other uses faithfully flat contraction of the powers. Consequently `ordAlongEq_comap_of_isPullback_specMap` preserves the order along the center under extension of fields. `leOrdAlong_comap_of_flat` needs only flatness for the lower bound.

In characteristic zero with fixed smooth relative dimension, `weakTransform_comap_of_orderAlong_of_isPullback_specMap` combines these facts with the exceptional-power formula to commute the weak transform with field extension for an exact-order smooth center. `IsOrderSeq.weakTransformSeq_pullback_of_isPullback_specMap` iterates it at every stage. For marked sequences, `IsOrderGeSeq.markedTransformSeq_pullback_of_flat` instead commutes the controlled transforms with any flat morphism under the stated smoothness and order hypotheses; the mark already supplies the exceptional exponent.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/BaseChangeOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
