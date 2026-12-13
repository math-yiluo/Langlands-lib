# The Fourier transform of the adjacent column box

Write $r=m+1$. The measurable equivalence `adjacentColumnRow` sends a column to the row obtained by reversing and negating its entries. Taking the unique coordinate in each row, permuting the factors, and negating each coordinate all preserve the respective product measures. Thus `adjacentColumnRow_preserving` identifies the rectangular and row measures formed from the same scalar Haar measure.

For a row $x$, `adjacentColumnBox_fourier` proves

$$
\int_{X\in P_j} \psi(-X_r)\,\psi\left(\sum_i x_i X_i\right)\,dX
= \operatorname{vol}(\mathfrak p^j)^{-r}\,\mathbf 1_{e_r+(\mathfrak p^j)^r}(x)
$$

under `IsRowSelfDual` for the supplied measure and character. Here $P_j$ is `adjacentColumnBox` and $e_r$ is the last basis row. In the new coordinates the phased box is `equalRankRowPhaseCutoff`. Pairing with the negative reverse of $x$ gives the displayed bilinear phase. The Fourier pair `equalRankFirstRowTest_fourierPair` and row Fourier inversion give the normalized first-coordinate test on the reversed row. The identification `equalRankFirstRowTest_reverse_eq` then gives `equalRankNormalizedLastRowTest` at $x$.
