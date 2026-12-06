# Weyl character identity in product diagonal coordinates

Over an algebraically closed field of characteristic zero, the rational
points of the diagonal torus have one unit coordinate for each matrix entry
on the diagonal and one for the scalar. A character of this
torus is a Laurent monomial in those coordinates. In the Weyl alternant,
`diagonalWeylGroupEquiv` replaces each reflection group element by a family
of block permutations with the product of their signs. Reindexing by the
inverse family moves the permutations from the exponents to the coordinates
using inverse pullbacks. The scalar monomial is fixed and factors out.

The shift \(\delta\) is zero on the scalar and has exponent \(n-1-j\) in
position \(j\) in each block. For a base whose simple roots have the form
\(e_{i,j}-e_{i,j+1}\) in block \(i\), the simple coroot pairing is
\(\delta_j-\delta_{j+1}=1\). `diagonalWeylCharacterTrace` applies
`weylCharacterIntegralShiftTrace`
with this shift to a matrix representation of highest weight \(\lambda\).
It replaces the two abstract alternants with their product coordinate
expressions. The resulting identity multiplies the rational matrix trace
by the alternant of \(\delta\) and gives the alternant of
\(\lambda+\delta\).
