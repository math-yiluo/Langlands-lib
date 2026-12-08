# The unitary Vandermonde in inverse Cayley coordinates

For a circle value \(z=e^{it}\) with \(z+1\ne0\), its inverse Cayley image
is \(1-2/(z+1)\). This is purely imaginary by the compatibility of the
Cayley transform with the unitary involution. Its imaginary coordinate
`unitaryCayleyAngle` is smooth where \(z+1\ne0\) and has derivative \(1/2\)
at zero. Evaluation on the individual matrix factors and the diagonal
ring homomorphism give the same Cayley coordinates for the diagonal
matrix torus point.

For two circle values \(z,w\) in the chart, the difference of the
inverse Cayley images is \(2(z-w)/((z+1)(w+1))\). Multiplying over all
ordered positive roots gives `vandermonde_eq_unitaryCayleyVandermonde`.
The multiplier contains one factor \(1/2\) per positive root and one
factor \((z_k+1)^{n-1}\) per coordinate in each unitary factor. The
exponent \(n-1\) counts the other coordinates in that factor. The product
extends smoothly through collisions and is invariant under coordinate
permutations within each factor. It is nonzero wherever all \(z_k+1\)
are nonzero. Near zero that condition holds, so the two Vandermondes
have the same regular locus in the corresponding coordinates.
