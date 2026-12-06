# The run of a refining state as an explicit chain

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.ChainRun`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`chainRun ρ Y L` pulls a list of centers for a parent monomial state L to a refining state Y. At each step it takes all faces of the current nerve of Y whose component images under ρ belong to the parent center, blows up both states, and extends ρ to the new components. `chainMap` and `chainStateY` record the resulting component map and refining state. Their append laws split a chain at the state and map reached by the first sublist.

`phase_chain` assumes refinement and the lower-phase `Star` conditions on both states. The choice in the refining state is exactly the preimage of the parent choice, including simultaneous nonemptiness, and refinement survives blowing up the matched centers. Induction identifies the list of centers and the final state. `phases_chain` iterates that comparison; `step3_chain` gives it for the full monomial run, with the final states related by the chain map.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/ChainRun.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
