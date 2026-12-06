# Functoriality under refinement: the run on `Y` is the preimage of the run on `L`

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.RefinePhase`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`refineRun ρ` filters the nerve of a successively updated state by asking which faces map under ρ into each specified parent center. `refineRun_getElem?` reads this comparison at a position using the state after the preceding centers. The run is insensitive to changing ρ outside the live range reached by the run.

`phase_refine` matches the two choices by image and preimage under a refinement, and extends the component map at each blow-up. `phases_refine` combines the successive comparisons. `step3_refine` provides one extended component map agreeing with the original on initial live indices, refining the final states, and matching the entire run in both directions at each list position. The refining center is the filter of the current refining nerve over the corresponding parent center; no steps are skipped.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/RefinePhase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
