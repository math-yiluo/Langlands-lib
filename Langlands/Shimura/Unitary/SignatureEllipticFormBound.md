# Nonvanishing of the elliptic signature pairing

Let \(J=\operatorname{diag}(1,\ldots,1,-1)\) in dimension \(m+1\), and let \(T\) be a diagonal matrix with distinct unit complex entries. The lemma `signatureMatrix_diagonal_form_ne_zero` proves that \(u^*JTu\ne 0\) for each nonzero \(u\) with \(u^*Ju\le 0\).

Expanding the two forms gives the hypotheses of `eq_zero_of_normSq_sum_eq_of_le`. If the pairing vanishes, the positive coordinates give a weighted sum of unit complex entries equal to the negative weight times the last entry. Multiply by the conjugate of the last entry and take real parts. Each positive-coordinate factor has real part at most one, with equality only if its entry equals the last entry. The cone inequality forces equality for every term with nonzero weight. Distinctness forces all positive weights to be zero, and the sum identity then forces the negative weight to be zero.

`signatureMatrix_two_diagonal_form_ne_zero` proves nonvanishing for every nonzero vector in dimension two. The equality of the two complex terms gives equality of their weights by taking norms. Subtracting the distinct entries then forces this common weight to vanish. The proof also gives the change-of-variables identity for the pairing under a similitude and the lower bound on the last coordinate of a vector with signature norm at most \(-1\).

These are elementary consequences of the diagonal Hermitian form in `HarrisSignatureCharts`. They give a pointwise nonvanishing criterion for the distinguished elliptic matrix after diagonalization.
