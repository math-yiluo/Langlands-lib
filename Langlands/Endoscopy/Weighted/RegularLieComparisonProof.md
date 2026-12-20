# Reduction masses and stable subtraction at a common label

`regularLieComparison` proves
[`RegularLieComparisonStatement`](RegularLieComparison.md) for the two
families of towers of a single based datum. The mass comparison holds
for every match. Equality of stable values on the integral locus uses the
ordinary comparison, while vanishing outside that locus uses geometric
support in just the field under consideration.

## Mass of the positive subgroup

`RegularLieTower.mass_eq` takes a common stable label $z$ from
`RegularParameter.Matches`. Apply `regularChartComparison` with the two
representatives and character charts in the towers. The compatible label
fields supply the quotient conditions. In each field `tameOperatorStatement`,
`tameEquivariance` and `toralAlgorithm` supply the three tame inputs.
Under the Levi condition and invertibility of the Weyl group order over
$\bar k$, both `reductionMass` expressions are equal to
`labelOrbitMass z.val`. This argument needs no integrality hypothesis.

## From ordinary sums to stable values

Fix a family of measures `m` induced at every node and class by one
reduction Haar measure on the tower's torus. The vector of stable sums
computed with `m` witnesses `TorusLieTower.Evaluates`. Its value at the
distinguished node therefore satisfies `IsReductionValue`. Applying
`isReductionValue_iff` identifies that value with `reductionValue` in
`ReductionMeasures.value`. In the reverse direction the equivalence at
`reductionValue` gives an evaluation, from which `exists_reductionMeasures`
extracts such a family.

For an integral match, the equality of masses allows `OrdinaryComparison`
to supply `ComparedAtFacet` at $q=|k|$. The latter gives reduction measures
on both sides and a relation containing the two distinguished nodes.
At every related pair, `FacetComparison.trivial_eq` gives equality of the
ordinary sums with trivial character. This uses the class bijection and
the common positive change of centralizer measure for each pair of classes.

`ComparedAtFacet.value_eq` applies `StableTower.transport` with constant
multiplier one. At a related pair the proper parameters are in bijection,
their children are related and their subtraction coefficients agree.
Thus the transport theorem carries equality of the input sums through
the recursive subtractions, including those at the two distinguished
nodes. The identification by `ReductionMeasures.value` on each side
gives equality of the canonical scalars.

## Vanishing outside the integral locus

For a nonintegral parameter, `Supported` rules out every translate of
each class representative in the unit lattice at every node. Using a
family from `exists_reductionMeasures`, `Supported.zero` applies
`LieSumData.value_eq_zero` at each node and then `StableTower.stable_zero`
to the full recursion. Applying this argument separately to the two
families proves both vanishing assertions without requiring a match.
