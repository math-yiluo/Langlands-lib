# Clause (3) of marked order reduction: agreement with order reduction for ideals

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Clause3`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero triple T in `BOClass n m`, `eq_BO_of_maxOrd` identifies the marked sequence for `(T, m)` with ordinary order reduction when the boundary index is empty and the ideal has maximum order m. With empty boundary the nonmonomial triple is T itself, so the first round of Step 1 has index m and is exactly the ordinary sequence. Its marked and weak transforms coincide, and the final order drops below m; this terminates Step 1 and makes Step 2 empty. The new monomial factor has order bounded above by that of the transformed ideal, so Step 3 is empty by `step3Seq_eq_nil_of_maxOrd_lt`. That lemma uses the fact that no face of the monomial input has exponent sum reaching the mark, so the combinatorial algorithm has no step to realize.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Clause3.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
