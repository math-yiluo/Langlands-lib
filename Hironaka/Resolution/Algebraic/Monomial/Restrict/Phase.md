# Functoriality under restriction: the induction along the run

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict.Phase`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`phase_restrict` compares a direct phase on D with a phase on an ambient state N when D is related by renumbering to a substate P of N and both runs satisfy the lower-phase conditions. If an ambient choice meets the restricted nerve, the direct choice corresponds to its visible faces and the renumbering extends over the new indices. Otherwise the ambient step contributes nothing to the restricted run, and the renumbering persists because the restricted nerve does not change. The proof recurses on the ambient phase and `phases_restrict` concatenates the comparisons through successive phases.

`step3_restrict` specializes to an initial substate L of N. The direct run on L, with components renumbered, equals `restrictRun L` of the ambient run. The final direct and ambient-indexed restricted states have corresponding exponents, labels and nerves. The comparison is given by order embeddings of the natural numbers for components and labels that fix the initial live indices. These extend the strictly increasing maps on the final finite ranges.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict/Phase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
