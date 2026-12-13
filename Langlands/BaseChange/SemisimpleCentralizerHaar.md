# Two-sided Haar measures on semisimple general linear centralizers

`glCentralizerMatrixProductEquiv` turns an algebra isomorphism from a matrix
commutant to a finite product of matrix algebras into a continuous group
isomorphism from the general linear centralizer to the product of the general
linear groups of the factors. The units of the commutant are precisely the
units commuting with the given matrix. The algebra isomorphism and its inverse
are continuous for the finite-dimensional module topologies, and taking units
commutes with finite products.

For a semisimple matrix, `exists_centralizer_matrixProduct` gives these factors
over finite local field extensions. Each general linear group has a two-sided
Haar measure. Taking the product and transporting it to the centralizer proves
`exists_twoSidedHaar_glCentralizer_of_semisimple`. A matrix killed by an exponent
\(m\) that is nonzero in the field is annihilated by the separable polynomial
\(X^m-1\), so the conclusion applies to such a matrix.

The finite-order centralizer in the unit descent of Kazhdan and Patterson,
*Towards a generalized Shimura correspondence* (1986), §5, is a case of this
construction.
