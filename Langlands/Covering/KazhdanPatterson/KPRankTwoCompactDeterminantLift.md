# A compact determinant lift for adelic GL₂

`determinantDiagonal` maps an idèle $a$ to the point $\operatorname{diag}(a,1)$ of the upper triangular parabolic. It is a continuous homomorphism by continuity of `diagonalLevi` and of insertion into the first coordinate. Its composite with the inclusion into the full group and `ordinaryDeterminant` is the identity, by `ordinaryDeterminant_diagonal`.

`determinantDiagonal_mem` shows that replacing a point $g$ of the standard compact by $\operatorname{diag}(\det g,1)$ preserves membership in that compact. The identity `project_diagonal` computes the new matrix after any scalar ring homomorphism from the adèles. At real and complex places the determinant of a unitary matrix is unitary, so the diagonal matrix is unitary. At each finite place the determinant belongs to the integer subring because the entries do. The proof applies the same argument to the inverse matrix.

For any maximal compact $K$, `adelicGLMaximalCompactConjugacy` gives a point $b$ conjugating $K$ to the standard compact. Since determinant is conjugation invariant, the image of $\operatorname{diag}(\det t,1)$ lies in $bKb^{-1}$ for every $t\in K$. This supplies the `CompactDeterminantLift` in `exists_compactDeterminantLift` for the standard Borel subgroup.
