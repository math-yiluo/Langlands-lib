# Subdivisions of divisor families

Module `Hironaka.Resolution.Algebraic.Kol07.RefineFamily`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`DivisorFamily.Subdivides F G` means that at each point the members of F passing through it inject into those of G with equal ideal stalks. The assignment is pointwise; no global assignment of indices is required. `subdivides_refl` and `subdivides_trans` give a preorder relation, and `subdivides_comap` pulls the relation back along any morphism, and `subdivides_of_cover` shows it is local on a covering family of open immersions.

`hasSncWith_of_subdivides` transports normal crossings with a center from G to F using the same regular parameters. `subdivides_totalTransformAlong` preserves subdivision after taking total transforms with an invertible distinguished ideal: the strict-transform stalk is computed by saturation and the distinguished component is matched to itself. Consequently `isOrderSeq_of_subdivides` and `isOrderGeSeq_of_subdivides` permit replacing the original boundary by a subdivision without changing the blow-up sequence or its order bound.

`subdivides_collapse` proves that a family subdivides its collapse along pairwise disjoint selected members. At each point only one selected member can contribute a nonunit factor to the collapsed ideal stalk.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/RefineFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
