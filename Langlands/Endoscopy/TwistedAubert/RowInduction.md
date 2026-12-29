# Inducing a whole cell in row order

In the geometric lemma argument of AGIKMS §4.3, pp. 84–86, a whole cell sends each inducing block to a single row. This module derives the corresponding equivalence of ordinary induced representations. It treats the induction step separately from the orbit integral and from compatibility with the outer automorphism.

Let `x` assign the columns of the source shape `B` to the rows of the target shape `C`. Choose refinements `S` and `R` realizing the two intersection Levi subgroups. By `source_shape` the flattened source equals `B`. Thus every element of the source Levi belongs to the refined Levi (`source_full`). The full refined Jacquet equivalence then removes the source quotient.

`coefficient` transports the quotient through the two subgroup identifications and Weyl conjugation. `transportedCoefficient` checks the action after pulling back to the flattened target Levi by comparing the embeddings of both conjugated elements into the ambient general linear group.

`geometricInduction` first applies transitivity of normalized induction, then passes from composed to flattened induction and transports the coefficient. The flattened target is the stable sort of the columns by row. `transportInduced` identifies its inducing tensor by permutation and removes the zero twists. The resulting representation is the zero-parameter induced model for the sorted list.

`geometricInduction_eval` computes this composite at any group element. Evaluate the outer section there and the inner section at the identity, apply the full Jacquet equivalence, and reindex the tensor. The evaluation formulas for the two transitivity steps give the first two evaluations. The zero-twist identifications act by identity on each vector, so only tensor reindexing remains after coefficient transport.
