# The measure decreases under Kollár's choice

Module `Hironaka.Resolution.Algebraic.Monomial.Measure`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a phase of size r, assume `Star s` for all s < r. If a new face consists of old indices T₁ and the exceptional index for a chosen P, choose c in P outside T₁. `total_newFace_lt` compares it to the old face T₁ ∪ {c} of the same size. The new sum plus m equals the old sum plus the sum on P with c deleted. That deleted face has smaller size than r and sum below m, also when empty, so the new sum is strictly smaller.

`total_le_maxTotal_of_mem_blowUp_faces` concludes that at any size a face reaching the old maximum must be a surviving old maximizer. `measure_blowUp_lt` gives strict lexicographic decrease of the maximum r-face sum and its multiplicity when the choice is nonempty: if the maximum stays constant, at least one old maximizer was removed. `measure_blowUp_le` gives nonincrease at every size, and `star_blowUp` preserves the lower-size bounds.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Measure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
