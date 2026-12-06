# Monotonicity of the dimension-bounded classes

Module `Hironaka.Resolution.Algebraic.Stage.Mono`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Triple.hasDimLE_mono` enlarges a dimension bound from `n′` to `n` when `n′ ≤ n`, keeping the same relative dimension witness. `Triple.boClass_mono` and `MarkedTriple.bmoClass_mono` apply this enlargement to the ordinary and marked classes, leaving the order bound and the equality of the mark unchanged, respectively. These are inclusions of domains, not equality of the sequences assigned at two stages.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/Mono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
