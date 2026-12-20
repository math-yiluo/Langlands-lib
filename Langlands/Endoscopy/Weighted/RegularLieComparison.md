# Comparing reduction values for one root datum

`RegularLieComparisonStatement` concerns two families of regular Lie
towers for the same based datum, action and Levi, with compatible tame
coordinates `P,Q` over one finite field $k$. It assumes the Levi condition
and invertibility of the Weyl group order over the algebraic closure of
$k$. For every pair of parameters with a common admissible stable label,
the positive subgroups of the two tori have equal prescribed reduction
masses. This follows from `RegularChartComparisonStatement` by expressing
both masses in terms of the same label.

For a tower `D`, `ReductionMeasures` requires a common reduction Haar
measure on its torus inducing the stabilizer measures at every node and
class. `ComparedAtFacet` asks for such measures on each tower and a
relation containing their distinguished nodes. `StableTower.Matches`
with multiplier one pairs all children of each related pair and equates
the coefficients of the subtractions. At each related pair the ordinary
classes must be in bijection with `LieSumData.FacetComparison` for
$q=|k|$, with common hyperspecial normalization parameters and the same
positive change of centralizer measure on each pair of classes.

`OrdinaryComparison` asks for these data only on integral matches and
allows use of equality of the reduction masses in constructing them.
Under this hypothesis the reduction values agree there. This implication
uses the ordinary facet comparison and transport through the full stable
subtraction. The ordinary comparison is a separate analytic input.

Finally, `Supported` requires every translate of any class representative
lying in the specified unit lattice to imply integrality of the parameter.
For a nonintegral parameter this forces the entire stable value to vanish,
independently on either side. These conditions separate the use of
ordinary integrals on the integral locus from the geometric support test.
