# Root field norms and the scalar law for the quadratic star sign

`KPStarSignScalarLawOnRegularPowers F r n` states that the quadratic sign
identity of Kazhdan–Patterson, *Towards a generalized Shimura correspondence*
(1986), Theorem 2.1 (ii), holds for every scalar and every matrix \(g\) in
\(\mathrm{GL}_r(F)\) whose power \(g^n\) is regular semisimple, when \(F\) is
a characteristic-zero local field and \(n\) is even.
`kpStarSignScalarLaw_of_regular_pow` proves this statement.

Over an algebraic closure, a basis diagonalizing \(g^n\) also
diagonalizes \(g\), since \(g\) commutes with \(g^n\) and its eigenspaces
are one-dimensional. If two eigenvalues of \(g\) had zero sum, their
even powers would coincide. The proof uses this to ensure that the
pairwise sums and \(R(g)\) are nonzero.

The norm of a sign entry in an irreducible root field is the product
of its images under the base-field embeddings. The proof identifies
the embeddings by their values on the adjoined root and uses
separability to count each root once. Combining the products over all
irreducible factors gives a product over the roots of the
characteristic polynomial. The first entry gives \(\det g\).
Evaluating the characteristic polynomial at the negative of a root
and cancelling the term \(2x\) gives the product of its sums with the
other roots. The second entries therefore give \(R(g)^2\), with each
unordered pair occurring twice.

The factor scaling formula gives a quadratic symbol with second
argument \((\det g)^{r-1}R(g)^2 a^{r(r-1)}\). The latter two factors
are squares. The factor involving \((-1,R(g))\) contributes the
symbol of \(a\) against \((-1)^{\#\{i<j\}}\), since the determinant
defining \(R\) is homogeneous of that degree. In rank zero, the
characteristic polynomial and both determinants are one.
