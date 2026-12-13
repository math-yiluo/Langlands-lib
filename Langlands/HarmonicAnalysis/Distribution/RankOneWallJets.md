# Elimination of a distribution supported on the rank-one wall

`HasRankOneRadialBoundaryEquation` expresses a weak equation with
a source depending only on the restriction of the test to \(q=0\).
The operator has a nonzero multiple of \(4q\partial_q^2+2\partial_q\)
and a term commuting with multiplication by powers of \(q\).

`eq_zero_of_rankOneRadialTransposeTest_on_wall` proves uniqueness
among distributions with finite transverse jet order. If the order
is at most \(n\), test the equation on \(q^{n+1}g\). Every term that
retains \(q^{n+1}\) has zero evaluation, by the product rule for
transverse jets. The radial transpose leaves the term
\((n+1)(4n+2)q^n g\), whose coefficient is nonzero. The source
also has zero evaluation since the test vanishes on the wall.

In the one-dimensional normal space, every factorial-normalized
extension of an order-\(n\) jet is a test of the form \(q^n g\).
Thus the order-\(n\) coefficient vanishes. The transverse coefficient
lemmas lower the order, and the same argument at order zero proves
that the distribution vanishes.
