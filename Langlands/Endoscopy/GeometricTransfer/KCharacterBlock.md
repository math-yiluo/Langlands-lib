# A square transfer matrix from character shifts

This is the selection step in a finite inversion argument for real K-spaces, following the character orthogonality underlying Mœglin and Waldspurger, vol. 1, I.4.9 and I.4.13. The proof uses the regular representatives and finite class group of `KRowClasses` and the separation criterion of `KRowShifts`.

Let $H$ be the finite group of classes, $x_i$ the label of column $i$ and $b_i$ the transfer factor in that column of the base row. A `Selection` chooses rows from the original family and labels them bijectively by the complex characters of $H$, so that the row labelled by $\chi$ is a shift by $\chi$ of the base row. Distinct labels give distinct actual rows by uniqueness of a shift between given rows. The selected rows and the columns have the same cardinality by finite abelian duality. If the available shifts separate $H$, `Separates.selection` constructs such a selection indexed by the columns themselves.

For distinct $i,k$, the ratio of factors in a selected row has the form

$$\Delta_{ji}^{-1}\Delta_{jk}=\chi_j(x_k/x_i)b_i^{-1}b_k.$$

Choose a character $\psi$ nontrivial on $x_k/x_i$. Multiplication by $\psi$ permutes the character labels and multiplies the ratios by the same number $\psi(x_k/x_i)\ne 1$. This proves `Selection.separate`. Given nonzero determinant roots constant across each row, `Selection.block` applies `KDiagram.exists_block` with these permutations and the common representatives. `Separates.block` extracts a square block with the original coefficients from a possibly infinite family of rows. It assumes the shift and norm locus hypotheses of `OrbitRows` and `Separates`.
