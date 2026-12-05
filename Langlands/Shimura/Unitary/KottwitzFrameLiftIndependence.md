# Independence of the right-frame Kottwitz polynomial from the dual torus lift

Module `Langlands.Shimura.Unitary.KottwitzFrameLiftIndependence`.

The right-frame Frobenius operator of `KottwitzFramePolynomial` is the
square of the normalization scalar times the inverse of the ordinary
Frobenius operator. The square is fixed when the parameter varies.
In `kottwitzFrameCharpoly_twistedConj`, the norm formula turns twisted
conjugacy of the dual group parameter into ordinary conjugacy in the
semidirect product. Applying the Kottwitz representation gives conjugate
invertible operators. Their inverses are conjugate by the same map, and
the common scalar multiple preserves that conjugacy.

The rationality of the Frobenius-invariant cocharacters at a prime
unramified in the CM field is proved in `KottwitzFrobeniusOrbits`.
Two normalized lifts of a fixed principal-series parameter pair equally
with all such cocharacters. Over an algebraically closed field, the
coboundary construction of `KottwitzLiftIndependence` then gives twisted
conjugacy. The same module extends the character from the rational
cocharacters to the geometric lattice, which gives a normalized lift
for every parameter. Thus `isKottwitzFramePolynomialOver_iff_forall_lifts`
replaces the choice of a particular lift in the polynomial relation
with a calculation for every lift of the chosen parameter.

For the square root, changing its sign multiplies the normalized lift
by the central element `epsilonHat`. The sign identity for the
right-frame polynomial, already proved in `KottwitzFramePolynomial`,
then gives `isKottwitzFramePolynomialOver_iff_of_sqrtPrime`.
