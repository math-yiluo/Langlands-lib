# Determinant-twisted character densities of irreducible Levi representations

Let \(F\) be a characteristic-zero nonarchimedean local field, let \(M\) be
the product of the general linear groups in a positive-rank block shape, and
let \(\kappa\) be a circle-valued character of \(F^\times\).
`KappaLeviCharacterIrreducibleStatement` gives a locally integrable twisted
character density for an irreducible admissible complex representation of \(M\)
and an endomorphism covariant for the restriction of \(\kappa\circ\det\) to \(M\).
The density is locally constant at each element whose blocks are regular
semisimple.

The character density on each general linear group is the
determinant-twisted character result of Henniart–Lemaire (2010), §2.7,
pp. 50–51. The Levi extension uses the irreducible factorization and the
finite external tensor product formula for character densities.

In the Lean proof a zero endomorphism has zero density. Otherwise the
endomorphism gives an equivalence from the character twist to the original
representation. The determinant of the block diagonal embedding is the
product of block determinants. A twist of the external tensor product
therefore twists each block by its determinant character. The factor
subquotient theorem and irreducibility give an equivalence from each twisted
factor to its original factor. Scalar Schur identifies the transported
endomorphism with a scalar multiple of the tensor product of these
equivalences. The product of the block densities, multiplied by that scalar,
represents the twisted distribution by `isTwistedCharacterFunction_external`
and invariance of the twisted distribution under representation equivalence.
Continuity of the coordinate projections gives local constancy at every
blockwise regular point.
