# Characteristic polynomial coordinates

The theorem `nilpotentFiber` proves `NilpotentFiberStatement` from
`Langlands.Endoscopy.Generic.NilpotentFiber`. Its invariant map takes the
coefficients below the leading term of the characteristic polynomial, using
`polynomialLowerCoefficients` from `Langlands.Analysis.PolynomialRootClustering`,
and writes this tuple in $F$-coordinates.

Let $n$ be the size of the finite index set. The private lemma
`continuousCoefficients` shows that the map sending a matrix over $E$ to these
$n$ coefficients is continuous. As in `continuous_matrixCharpolyLowerCoefficients`
from `Langlands.LinearAlgebra.MatrixSpectralClustering`, which treats the index
set `Fin n`, each coefficient is the evaluation of a universal integer polynomial
(`Matrix.charpoly.univ`) at the matrix entries. The lemma uses this description
on an arbitrary finite index set.

The coefficient tuple lies in $E^n$, a finite-dimensional $F$-vector space. Its
coordinates in Mathlib's chosen $F$-basis give an $F$-linear bijection onto $F^b$,
where $b$ is the $F$-dimension of $E^n$. This map is continuous for the module
topology. Restriction to the subspace $V$ is continuous too, so the invariant map
$\chi$ is continuous. The characteristic polynomial is unchanged by conjugation,
since $AB$ and $BA$ have the same characteristic polynomial
(`Matrix.charpoly_mul_comm`), so $\chi$ is $G$-invariant.

The coordinate map is injective. So $\chi(x)=\chi(0)$ means that the
characteristic polynomials of $x$ and of $0$ have the same coefficients below
degree $n$. Both are monic of degree $n$, so `polynomial_eq_of_lowerCoefficients_eq`
shows that they are equal. The characteristic polynomial of $x$ is then $X^n$,
and Cayley–Hamilton gives $x^n=0$. In the converse direction, Mathlib's
`Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent` shows that the difference
between the characteristic polynomial of a nilpotent matrix and $X^n$ is a
nilpotent polynomial. Over a field this difference vanishes, so $\chi(x)=\chi(0)$.
