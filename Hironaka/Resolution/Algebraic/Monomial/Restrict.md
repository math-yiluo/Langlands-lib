# Functoriality of the combinatorial Step 3: the definitions

Module `Hironaka.Resolution.Algebraic.Monomial.Restrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MonomialState.Sub L N` holds when the two states have identical bounds, counters, labels and exponents, and the nerve of L is contained in that of N. `restrictRun` filters each listed center by the nerve of the current state and omits it when nothing remains. The recursive state still advances by `blowUp` with the original unfiltered center, so the output retains the ambient indexing of subsequent steps.

`MonomialState.Refines ρ Y L` is a different comparison. It requires the same dimension bound, mark and label count, and a map ρ taking each live component of Y to a live component of L of the same label and exponent. It is injective on each face, maps faces to faces, and every face of L lifts. Distinct components need not have distinct parents globally.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
