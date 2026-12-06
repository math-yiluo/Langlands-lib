# Step 2.4 of order reduction: closed embeddings

Module `Hironaka.Resolution.Algebraic.OrderReduction.ClosedEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`maxContactCase_bdData_eq_pushforward` is the closed-embedding identity for the maximal-contact construction at mark one. Over a characteristic-zero field, the initial boundary is empty, Y is a smooth divisor, and the ambient ideal is the direct image of an everywhere nonzero ideal J on Y. The initial dimension is bounded by n, and the boundary-clearing data come from a smaller-dimensional marked assignment with tuned-mark domain, order drop and smooth and field-change compatibility.

Step 2.1 has no centers because the initial boundary is empty. Thus in Step 2.2 the strict transform of Y is the distinguished member at position zero. The boundary-clearing closed-embedding formula identifies its output with the pushforward of the inductive assignment on the corresponding marked triple of mark 1 on that member, with J transported (`Hironaka.BD.eq_pushforward_of_quotient`, from another file). The right side of the theorem is this pushforward preceded by the Step 2.1 sequence, which is empty. The proof handles maximum order one by identifying the tuned mark-one sequence with Step 2; below one both ambient stages are empty. The equality is stated for the maximal-contact case with this specified hypersurface and these inductively constructed data.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/ClosedEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
