# Polynomial continuation from the integral simple root data

`unramifiedPolynomialIntertwining` proves the existence of the cleared
intertwining family for every Weyl element. The starting point is the standard
intertwining integral in Casselman, *The unramified principal series of
p-adic groups I. The spherical function* (1980), §3, printed pp. 397–399
(Theorem 3.1 and Lemma 3.2), with compact conventions from §1, pp. 390–392.
The finite Laurent formulas at all characters are derived here.

`polynomial_of_balls` combines the conditional analytic reduction
with the wall retraction and the computation of both moduli.
The hyperspecial chamber theorem and the Borel Iwasawa theorem supply the Iwasawa structure,
which allows `unramifiedSimpleRootGeometry` to deduce the radical
decomposition and modulus identities from the simple root balls.
`unramifiedSimpleRootBalls` supplies the balls directly from the rational
models, using integral root coordinates, subgroup indices and contraction
under torus translation.

In `unramifiedPolynomialReduction` the volumes of successive balls give
the rank-one spherical integral by summation over shells. Clearing the
denominator gives the numerator on the spherical vector. The resulting
compact formulas on each fixed level express every output value as a
finite sum of input evaluations weighted by scalars and character values.
These formulas extend the simple operators to singular characters.
Induction on the number of inversions composes the operators, multiplying
the spherical numerators. The radical decomposition and absolute convergence
justify Fubini in the convergence cone, where the composite equals the
standard integral multiplied by the product of the rank-one denominators.
