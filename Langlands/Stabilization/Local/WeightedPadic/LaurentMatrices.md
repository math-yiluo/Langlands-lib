# Separated fractions for finite-dimensional operators

`Operator S A` asks for `LaurentLimit`'s `Fraction` in each matrix entry of
$A$ in fixed bases. This is an auxiliary calculation for the two directions
of a standard intertwiner. A finite phase polynomial satisfies the condition,
as does `IntertwinerFraction.imaginary` at $s+\phi(y)$ if $\phi$ is continuous
at zero, vanishes there, and the fraction is regular throughout $S$. Indeed
$\chi_x(s+\phi(y))=\chi_x(s)\chi_x(\phi(y))$, and the scalar denominator
can be inverted at zero displacement.

Composition and trace use matrix multiplication and the sum of the diagonal
entries. For inversion of an endomorphism continuous at zero displacement
and invertible there, the determinant is a fraction by its permutation
expansion. So are the entries of the adjugate, since each is the determinant
of a matrix with one row replaced by a coordinate vector. The determinant is
continuous at zero and nonzero there, so its inverse times each adjugate
entry gives the required fraction. The ring equivalence to matrices carries
`Ring.inverse` to the corresponding matrix inverse.
