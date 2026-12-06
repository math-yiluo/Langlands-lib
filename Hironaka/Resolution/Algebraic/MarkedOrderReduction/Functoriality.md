# Clause (2) of marked order reduction: smooth surjections

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Functoriality`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`tailAfterStep2` concatenates a supplied Step-2 sequence with the monomial step for its final induced triple. `tailAfterStep1` evaluates Steps 2 and 3 on the final triple of a supplied Step-1 sequence. The supplied sequences satisfy the marked order bound and have no empty centers.

For a smooth surjective pullback morphism between characteristic-zero triples in `BMOClass n m`, `tailAfterStep2_pullback` and `tailAfterStep1_pullback` transport these concatenations. The last-stage lift of the morphism is again smooth and surjective, and the induced triples carry the corresponding pullback data, so the next step commutes with that lift. Pullback of concatenation then gives `Hironaka.BMO.commutesWithSmoothSurjections` for the assembled assignment, using Step 1 compatibility on its actual sequence. No empty blow-ups are deleted here; this is the surjective case.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
