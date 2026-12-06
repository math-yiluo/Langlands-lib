# Transport of simple normal crossings along reindexings

Module `Hironaka.Resolution.Algebraic.Snc.SncOnTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The SNC coordinate condition at a point and on a set passes to any family mapped injectively to a known family with equal member ideals (`isSncAt_of_injective_components`, `isSncOn_of_injective_components`). In particular `isSncOn_subfamily_append_mono` allows a smaller subfamily while retaining the appended divisor. Conversely, `isSncAt_append_of_subfamily` restores the full appended family at a point provided every old member through it was retained; missing members away from the point impose no coordinate conditions.

`stepIdx` is the reindexing of a blow-up step: it sends the indices of `((E.totalTransform D).subfamily (extendPred p)).append (H.hironakaStrictTransform D)` (the selected members of the total transform, the new exceptional divisor among them by `extendPred`, and the strict transform of `H`) injectively into those of `((E.subfamily p).append H).totalTransform D`, matching the members (`component_stepIdx`, `stepIdx_injective`, through the left inverse `stepIdxInv`). Snc along a set therefore passes from the second family to the first. `isSncOn_subfamily_false_append`: on a scheme smooth over a field, a smooth divisor `H` appended to the empty subfamily has simple normal crossings along every set.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Snc/SncOnTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
