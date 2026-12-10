# Equality of proportional polarizations of the same degree

`DualWitness.eq_of_rational_multiple_of_hasDegreeSquare` identifies two
rationally proportional polarizations of degree \(d^2\), with \(d>0\), on an
abelian scheme of positive relative dimension \(g\) with a specified
algebraically closed field-valued point.

The proof clears the denominator in the rational equation. Cancellation of
integer multiplication on actual homomorphisms gives an actual cross-multiple
equation. `polarizationRayPositivity` gives a positive numerator. In the
specified geometric fibre, multiplication by a positive integer \(k\) has
degree \(k^{2g}\) by
`multiplication_isIsogeny_finrank_of_symmetricMultiplication`. The degree of
each cross-multiple is therefore \(k^{2g}d^2\). The degrees agree, so the two
positive integers agree, and cancellation gives equality of the
polarizations.

This is the degree argument for comparing two choices of an actual
polarization representative in the prime-to-\(p\) moduli comparison of
K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
Ph.D. thesis, Harvard University, 2008, Proposition 1.4.3.3. The multiplication
degree formula used here applies in arbitrary characteristic.
