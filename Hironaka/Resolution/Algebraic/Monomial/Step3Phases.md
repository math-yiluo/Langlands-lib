# Kollár's Step 3 on the monomial state, and its termination

Module `Hironaka.Resolution.Algebraic.Monomial.Step3Phases`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`phase r` repeatedly blows up the nonempty `choice r` and records its centers, assuming the `Star` conditions for all smaller sizes. It is defined by well-founded recursion on the lexicographic `measure r`, using two results of another file: the measure decreases at each blow-up (`measure_blowUp_lt`) and the lower-size conditions are preserved (`star_blowUp`). `phase_star` proves that the final state also satisfies `Star r`. `IsRun` records lists of successive nonempty choices at phases r with 1 ≤ r ≤ n; its final state is obtained by folding the blow-up operation over the list.

`step3` applies the phases of sizes 1 through n, preserving n and m. `step3_isRun` verifies the list, and `step3_maxOrd_lt` gives total below m on every final face, including the case n = 0 when there are no faces. `phaseFuel`, `phasesFuel` and `step3Fuel` are finite executable versions returning an option. `step3_eq_of_step3Fuel` certifies the result when the fuelled run succeeds, without claiming success for an arbitrary fuel bound.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Step3Phases.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
