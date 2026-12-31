# Cuspidal words in a row

A row refinement records the original column index of each factor of a row. `RowRefinement.word` reads these indices in the row's prescribed order. `word_sum` expresses a sum over that list as a sum over the original indices restricted to the given row, using the refinement's equivalence of index sets.

For the internal geometric comparison, `IsWord` records the total rank and an actual representation equivalence to a product of singleton segment factors associated to a list of column indices. No precedence relation or irreducibility is required. `word_of_product` constructs the equivalence for normalized induction at parameter zero when the factors correspond after rank transport. It identifies the two block shapes from their sizes, uses `ZeroParameter.compare`, removes the zero twists and identifies singleton segment induction with ordinary cuspidal induction.

`row_word` gives this realization for each grouped block. The refinement coefficients are the external tensors of the transported column factors. On each row the inverse of the equivalence removing the zero twists therefore gives the required parameter-zero chart.

For a continuous automorphism of the local field whose square is the identity, `pulled_row_word` applies the pinned pullback of normalized induction to the same chart. This reverses the list of factors and pulls each factor back. The equivalence from `PairedBy` then replaces each original label by its partner. The conclusions apply also to refinements obtained by sorting a whole geometric cell.
