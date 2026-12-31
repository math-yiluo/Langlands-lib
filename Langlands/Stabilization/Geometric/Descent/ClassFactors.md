# The two stabilizer orders in the simultaneous class sum

This is an algebraic reformulation of `RawInvariant.Projection`, derived
from the arrangement of the factors in Arthur's *A stable trace formula I.
General expansions* (`arthur-stable-trace-formula-I`). The measure ratio
comes from (1.4), p. 19, the source indicator and component stabilizer
from (2.4), pp. 27–28, and the central-unit division from (2.6), p. 30.
These calculations precede regrouping into the sums of *A stable trace
formula II. Global descent* (`arthur-stable-trace-formula-II`), (1.4),
pp. 12–13, and (2.8), p. 25, with the full rational component order in
the quotient.

For a simultaneous class $c$ at the given label, let $w(c)$ be its source
semisimple weight, $m(c)$ its rational component stabilizer order and
$n(c)$ its stabilizer order among central units. `RawInvariant.ClassFactors`
requires the same scalar $b(c)$ to satisfy

$$
f(y,\mu_y)\,r_y = w(c)\,m(c)^{-1} b(c)
$$

for every row $y$ of class $c$ at that label meeting the outside levels.
Here $r_y$ is the unit converting the chosen orbital measure into the
basis normalization. `SimultaneousClass.term` includes the projection
denominator as well. The class sum is

$$
a_{\mathrm{ell}}(e) = \sum_{c\in\mathrm{atLabel}(q,e,K)}
\frac{w(c)b(c)}{n(c)m(c)}.
$$

`projection_iff_factors` proves that projection is equivalent to finiteness
of this entire set, existence of measured representatives for every class,
and existence of factors satisfying both displays. `projection_iff_factors_of_good`
replaces finiteness by finiteness of the semisimple image when the levels
are hyperspecial away from $S$ and `FiniteFactors` holds.

Indeed the first display supplies class values and implies vanishing at
zero weight by cancellation of $r_y$. The second display then gives exactly
the sum in `ClassProjection`. Conversely multiply the measured class value
by $m(c)$ to obtain $b(c)$. At zero weight the class value already vanishes,
and otherwise the weight equals one and $m(c)$ cancels. `ClassFactors.eq_of_ne_zero`
proves uniqueness at nonzero weight given measured representatives. No
identification of $b(c)$ with a particular descendant's unipotent
coefficient follows from this algebraic equivalence alone.
