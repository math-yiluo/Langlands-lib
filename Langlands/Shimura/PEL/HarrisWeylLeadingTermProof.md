# Proof of the extremal term calculation

Scaling the last coordinate multiplies each permuted monomial by the power
of the parameter corresponding to the exponent that the permutation sends
there. After subtracting the last exponent, every such power is
nonnegative. The normalized identity thus extends to parameter zero by
continuity. Its numerator sum at zero is the sum over the stabilizer of the
last coordinate, since the surviving powers are exactly the zeroth powers.

The product formula for the Vandermonde expresses every cross factor
\(x_j-x_{\mathrm{last}}\) in the original denominator as the corresponding
factor \(x_j\) at parameter zero times \(1-x_{\mathrm{last}}/x_j\).
Multiplication by those factors gives the cleared identity for the
alternant of the Weyl character formula in Milne, *Algebraic Groups*
(2017), Theorem 22.52, p. 480, with its erratum. The removed factors
correspond to the index spinor character product of Labesse (1991), §2,
p. 609.
