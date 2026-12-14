# The tangent quotient in dual basis coordinates

Let $b$ be a Witt basis of a Dieudonné module $M$, let $b^*$ denote the dual basis after rationalization, and let $\Phi$ be dual Frobenius. The elements $\Phi b_i^*$ generate the dual lattice of $FM$. Indeed every element has a preimage by dual Frobenius, which belongs to the integral dual by `dualF_mem_upper`. Expanding in $b^*$ and applying Witt Frobenius to the coefficients gives `upperVector_sum`.

The residues of these elements under `boundary` span $(M/FM)^*$ by surjectivity. A combination of these residues vanishes exactly when the corresponding combination with Witt lifts of the coefficients belongs to the original integral dual. This is `boundaryVector_relation`.

Evaluating at the images of $b_i$ gives an injection of $(M/FM)^*$ into the space of columns over the residue field, since those images span. On the generators the columns are the reductions of the coordinates of $p\Phi b_i^*$ in $b^*$. Hence `boundaryVector_relation_iff` tests the relations by multiplication by the reduced matrix, and `boundaryEquiv` identifies the dual quotient with its column span. This coordinate description uses the quotient and scalar convention of `DieudonneTangentStatement`.
