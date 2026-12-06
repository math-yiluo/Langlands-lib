# The base change of a triple and of a smooth blow-up sequence along a field extension

Module `Hironaka.Scheme.BlowUpSequence.BaseChangeTriple`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For `σ : k → L` in characteristic zero, `Triple.baseChange` forms the Cartesian extension of the ambient scheme and pulls back the ideal and boundary. It retains the required smooth dimension, nonvanishing condition and simple normal crossings. `MarkedTriple.baseChange` keeps the mark. The `isBaseChangeOf_baseChange` lemmas record these compatibilities for the canonical projection.

The ordinary `isOrderSeq_pullback` preserves the exact center order and weak transforms; the marked `isOrderGeSeq_pullback` preserves the lower order bound and uses the controlled transforms. Both compare smooth centers and their transformed boundary data over the new field. The two `induced_isBaseChangeOf` lemmas identify the triple at every corresponding stage with the base change of the original induced triple. `IsPullbackOf.induced_isPullbackOf` also provides the ordinary induced-triple comparison for a smooth pullback over the same field when both sequences satisfy the order conditions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/BaseChangeTriple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
