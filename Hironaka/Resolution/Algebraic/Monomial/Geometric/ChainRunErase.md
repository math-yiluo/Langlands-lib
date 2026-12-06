# The run of a partially refining state as an explicit chain with skips

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.ChainRunErase`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`chainRunE` transports a list of parent centers to a monomial state by filtering its current nerve for faces whose images belong to the current parent center. If the filter is empty, the parent advances but the source state and component map do not change and no source center is emitted. Otherwise the source also blows up the filtered center and its component map is extended. `chainMapE` and `chainStateYE` give the final map and source state; the append identities and `IsChainE.append` compose those operations.

For a refinement Y of D, a renumbering relation from D to P, a substate P of N, and the corresponding composite component map, `phase_chainE` compares the two phase runs under the lower-phase conditions. It propagates the refinement, renumbering and substate data and distinguishes matched centers from skips. Iterating this gives `step3_chainE`: the full run on Y is the chain with skips of the full run on N, and that chain satisfies `IsChainE`: each step is a skip or a blow-up of Y along the nonempty set of faces over the parent centre, which is a centre of Y.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/ChainRunErase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
