# Order `≥ m` for a smaller marked ideal along the same sequence

Module `Hironaka.Scheme.BlowUpSequence.MarkedMono`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over any field `k` and for any `f : X ⟶ Spec k`, `isOrderGeSeq_of_le` says that a smooth blow-up sequence of order `≥ m` for `(X, J, m, E)` is one for `(X, I, m, E)` whenever `I ⊆ J`, at the same mark; no smoothness of `X` and no characteristic hypothesis enter. Marked transforms preserve the inclusion at each stage; order reverses it, so the lower order bound at the center remains valid. The smoothness and boundary conditions concern the unchanged sequence. This is a monotonicity statement for lower bounds on order, not preservation of exact order.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/MarkedMono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
