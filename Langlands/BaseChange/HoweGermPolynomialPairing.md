# The polynomial realization of the incidence-table pairing

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, I 9–10 (printed pp. 855–856),
defines the zero-one tables with prescribed row and column sums and
the two elementary and complete bases of the graded ring. In V 11
(printed pp. 877–878), the number of these tables computes the
pairing \((x_\alpha,y_\lambda)\) used in VII 2 (printed p. 887).

Here \(y_\lambda\) is represented by a product of elementary
symmetric polynomials. A table with column sums \(\lambda_j\) is a
choice of one subset of size \(\lambda_j\) per column. Choosing one
squarefree monomial per elementary factor gives exactly such a
table. The row sum at a variable is its exponent in the product.
Rows with exponent zero have every entry zero, so their inclusion
leaves the number of choices unchanged.

`coeff_prod_esymm_eq_incidenceCount` expands the product into a sum
over these choices. Extracting a coefficient counts precisely the
tables with the prescribed row sums. `howeGermPolynomialPairing`
applies this computation to a linear combination of the
`MvPolynomial.esymmPart` basis products. Every term has total
degree the sum of the column sizes, which is the partition rank.
This realizes the weighted sum of the pairings as a monomial
coefficient of a homogeneous polynomial.
