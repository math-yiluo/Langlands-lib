# Linear realization of the limiting prescription

The source for the limit is Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–187. The signed
coefficients and the application to induction are motivated by II.1.5,
pp. 194–196 and II.1.7, pp. 199–203. This construction gives linear
coordinates for that prescription under explicit convergence or integral
hypotheses.

## The two linear extensions

Fix a nontrivial filter. On its submodule of convergent complex families,
`limitOnConvergent` is linear by addition, scalar multiplication and
uniqueness of limits. `linearLimit` extends it to all families. Its value
is used as a limit only for convergent families.

Fix an orbital presentation and point measures as in `OrbitalBasis`.
`interpolate` extends the evaluation maps indexed by the chosen rational
orbit representatives and interchanges the arguments. Thus an assignment
of a family to each representative yields a distribution-linear family,
with linear dependence on the assignment. Composing in the target with
`linearLimit` gives `limitForm`. On each basic distribution with a
convergent family this is exactly its limit. For a unitary character,
induction over the span of the basic distributions proves convergence for
every geometric distribution when all the basic families converge. Any
linear form with these same basic limits agrees on the geometric dual.
Values on general algebraic distributions and extensions to divergent
families are auxiliary choices.

## Weighted sums and the unit

`intervalTests` assembles test-linear shifted summands with the signed
weights of `intervalSum`. One can use a different list of directions and
scales for each representative. `limitOrdinary` takes a family of shifted
sums linear in the test for each measure. It retains the twisted space,
normalizing point, compact open subgroup and Haar measure of volume one on
that subgroup. Its `r` is definitionally `limitForm` on the characteristic
function of the prescribed coset for that Haar measure.

For the filter of general positions at the identity, `normalized_of_shifted`
uses the height-orbit charts and ordinary shifted integral realizations in
`OnOrbit`. Under the flat intersection law and separation of constants,
`OnOrbit.normalization` supplies convergence of the signed sum. Eventual
equality of the interpolated family to that sum gives the unshifted
normalization required in `IntervalDescent`. The integral realization and
the agreement of the shifted families are hypotheses of this comparison.
