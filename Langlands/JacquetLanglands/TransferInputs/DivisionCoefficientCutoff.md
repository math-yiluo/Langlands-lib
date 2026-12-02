# Polynomial cutoffs for division orbital transfer

The reduced characteristic polynomial gives a vector of coefficients on the units of a
local division algebra. It is indexed below the degree of the split characteristic
polynomial. `RegularDivisionParameters` gives its conjugacy invariance and continuity
when that degree equals the reduced degree. The coefficient vectors are equal on
corresponding pairs, by the defining equality of their characteristic polynomials.

For monic polynomials of the same degree, equality of the lower coefficients gives
equality of the polynomials by reconstruction from their coefficients. The preimage
of a clopen coefficient set has a locally constant indicator on the split group.
The two indicators used in the orbital comparison are each
constant on a conjugacy orbit, so it factors out of the integral on the centralizer
quotient. The two factors coincide at corresponding points. If the division test is
already supported in that preimage, multiplying it by the indicator leaves it equal
to the original test. The split cutoff thus preserves matching and elliptic support.

This is a way to localize orbital transfer to a common neighbourhood of the matching
regular classes, as needed to pass from the matching-test trace identity of
Deligne–Kazhdan–Vignéras, §B.1.b (printed p. 79), to the pointwise character equation at
the opening of §B.1.f (printed p. 81); Badulescu, §5, proof of Proposition 5.8 (printed
p. 734), makes this passage with small matching tests near corresponding regular
elements.
