# The phase on the positive split tube

`rankOneWallPhase` divides the complex normal derivative at the origin by its norm. When this derivative is nonzero, the quotient specifies the unit phase seen from positive normal coordinates.

`RealCartanRootTriple.splitWallDenominator_eq_phase` applies this construction at a compact point of a rank-one wall in a theta-stable Cartan, assuming the zero group is the whole group. For every sufficiently small tangential coordinate and **all** positive normal coordinates the split denominator is this phase times the positive square root of the absolute Weyl discriminant.

This follows from the slice denominator square identity and the geometry of the split tube. The constant function one in the normalized numerator formula gives the denominator norm. On the connected regular tube, the square identity makes the ratio to that norm constant. To determine it, restrict to the central positive ray and divide the smooth denominator by the normal coordinate using `divide_wall`. The quotient is continuous up to the wall with value the normal derivative. Taking the one-sided limit in the constant-phase identity after cancellation gives the stated phase.
