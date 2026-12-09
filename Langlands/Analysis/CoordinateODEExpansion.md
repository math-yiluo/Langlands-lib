# Exponential-polynomial expansion for coordinate equations

Let \(U\subseteq\mathbb R^m\) be open and connected, and let \(p_i\) be
monic complex polynomials. If every coordinate slice of a function
\(f:U\to\mathbb C\) solves \(p_i(d/dt)f=0\) in direction \(i\),
`coordinateODEExpansion` expresses \(f\) on \(U\) as a sum of products
of monomial exponentials. The functions in each coordinate are indexed
by the roots of \(p_i\) with multiplicity. For an ordered root \(r_j\), the
power of the coordinate counts how many times \(r_j\) has already occurred.

The result uses `constantCoefficientLineODE` on coordinate intervals.
For each interval, finitely many evaluations determine the monomial
exponential coefficients by linear independence and analytic uniqueness.
On an open box, sample the first coordinate and expand each sampled
function in the remaining coordinates by induction. Linearity of the
coefficient recovery gives the product expansion. These local formulas
show that the original function is real analytic. The analytic identity
principle extends one local formula to the connected domain.
