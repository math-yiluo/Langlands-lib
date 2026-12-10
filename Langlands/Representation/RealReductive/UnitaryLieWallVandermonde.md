# The linear Vandermonde along a simple-wall normal

The Weyl transposition of two coordinates acts on an angle vector \(x\) by
subtracting \((x_{ik}-x_{il})\) times the normal vector \(e_{ik}-e_{il}\).
It fixes the hyperplane of equal coordinates and interchanges \(t\) and
\(-t\) on a normal line through that hyperplane.

The product `unitaryLieWallVandermonde` omits the factor of
`unitaryLieVandermonde` for the pair \(k<l\) in factor \(i\). Each remaining
factor is smooth, and the omitted factor on the normal line is \(2it\).
The full Vandermonde changes sign under the transposition, whose Weyl sign
is \(-1\). Cancellation of \(2it\) for \(t\ne0\) gives the evenness of the
complementary product. At \(t=0\) the two values coincide.

These are finite-product and coordinate consequences of the linear
Vandermonde in `UnitaryCayleyVandermonde` and its Weyl transformation
formula in `UnitaryExponentialVandermonde`. They give the polynomial factor
in the normal restriction of a weighted Lie orbital integral.
