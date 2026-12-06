# Functoriality of the tuned ideal under smooth pull-back and change of fields

Module `Hironaka.Resolution.Algebraic.Tuning.Pullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`W_comap_of_smooth` identifies the tuned ideal of a pulled-back ideal with the pullback of the tuned ideal, for smooth `g : Y → X` and `f : X → Spec k`. `W_comap_of_isPullback_specMap` makes the same comparison on a Cartesian extension-of-fields square in characteristic zero, taking the derivative ideals over the new field on the base-changed scheme. Neither equality changes `m` or `s`. The proofs distribute pullback over the supremum, finite products and powers, then apply the corresponding pullback formula to each iterated derivative ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Tuning/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
