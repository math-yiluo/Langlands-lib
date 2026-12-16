# Projected lattice heights on parabolic subgroups

Fix a permutation $e$ of the block labels giving the position of each block in an ordering. `InChamber B e p` says that the invertible matrix $p$ is block upper triangular in this ordering. Write $p_{ii}$ for `diagonalAt B p i`.

`InChamber.latticeHeight_eq` identifies the projected lattice height of each final segment $S$ of this ordering with

$$\sum_{i\in S}\log |\det p_{ii}|_F,$$

where the absolute value has the residue field normalization. This is the determinant interpretation of the final segment heights in the construction of `latticeWeight`.

Replace the rows outside $S$ by the corresponding rows of the identity. Block triangularity gives determinant $\prod_{i\in S}\det p_{ii}$ for this modified matrix. The same argument with all rows shows each factor is nonzero. Rows in $S$ only use columns in $S$, so the modified matrix takes the standard lattice onto the product of the projection of $pL$ to $S$ and the integral lattice on the remaining coordinates. Apply the change of variables formula `HarmonicAnalysis.haarMeasure_map_matrix` with `BaseChange.map_mul_residueAbsolute` to compute its Haar volume. The reference volume cancels and the logarithm of the determinant product gives the sum.
