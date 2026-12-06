# Step 3 and the dimension bound

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.RealizeDim`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`EqUpToDim` compares monomial states with all data equal except the dimension bound. `choice` and the `Star` conditions do not depend on that bound, and their blow-up transitions preserve this relation. Induction compares phase runs up to the smaller bound; higher phases in the larger run have no eligible faces because the smaller valid state has none of those sizes. `step3_eqUpToDim_le` therefore identifies the full lists of centers when the second state has the smaller bound. `realize_eq_of_le`: for n' ≤ n and a piece family valid for both (n, m) and (n', m), `Φ.realize n m hV = Φ.realize n' m hV'`, since the realization depends only on that list.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/RealizeDim.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
