# Restricting a whole grade to one row

`RowRestriction.factor` considers an external tensor product restricted to one coordinate group, allowing a group equivalence before insertion in that coordinate. It pulls the subquotient back along the inverse equivalence, applies the single-factor extraction lemma of [PieceTools](../../Representation/Classification/LeftCuspidalDerivative/PieceTools.md) and pulls the conclusion forward again. This only requires irreducibility of the tested constituent.

`restricted_row` applies this calculation after an equivalence to the tensor of row inductions. It converts between subquotients of the underlying representations and subquotients in the smooth category. `smooth_of_rows` also gives smoothness of a grade from the tensor description.

For a representation realized by a list of columns, `IsWord.support_eq` computes the cuspidal support of any irreducible smooth subquotient. Each singleton segment contributes its base once. This gives a sum of singleton multisets even when several columns have the same label. `IsWord.change_rank` allows the computation after identifying equal ranks. These are internal tools for comparing the two restrictions in the geometric comparison of AGIKMS §4.3.
