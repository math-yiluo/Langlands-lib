# Even orthogonal monomial matrices in the two bases

This module derives the matrix identities for `Even.ActionStatement` from the
column formula of `TitsMatrix` and the change of basis of `EvenOrthogonal.MatrixModel`.
Write $N(a)$ for the pinned matrix in split coordinates.

Pair each coordinate with its reversal and label the pair by an axis.
On these labels the permutation first interchanges the two sides of each
flipped axis and then permutes the axes identically on the two sides. Its
sign is $(-1)^{|a.\mathrm{flips}|}$. Opposite column coefficients have
product one, so the coefficient product contributes no further determinant
sign. The permutation commutes with reversal. These two facts also give
preservation of the split antidiagonal form.

If $g$ is rational and its scalar extension satisfies $gW=WN(a)$ for the
splitting basis $W$, `mem_of_read` transports form preservation and the
determinant calculation back through the injective field map. It gives a
point of the full orthogonal group with the prescribed readout and tests
membership in the special group by the flip count modulo two.

The final identities describe the two columns of $W$ in the middle plane.
A signed permutation fixing the last axis without a flip has equal
coefficients on these columns, so its matrix commutes with $W$. Reflecting
the second rational coordinate changes the chosen square root to its
negative, which exchanges the two split columns. Postcomposing the signed
permutation with the last flip preserves each crossing count and hence
each type D column coefficient. This proves the precise readout after
reflection in `E_read`, including the sign on each column.
