# Proof of the regular chart comparison

The argument first removes the choice of tame representative.
`RegularParameter.HasLabel.representative_at_point` starts from the tame orbit in
`HasLabel`. A graded list for one representative of this orbit can be
moved along the Levi Weyl element that takes its geometric point to the
prescribed representative. Equivariance of the labelling graph produces
a tame point above that representative with the same orbit of lists.

Apply this construction in both fields. Since the label orbits agree,
the lists differ by one Levi Weyl element $w$. Apply $w^{-1}$ to the
second tame point and precompose the second chart with $w$.
`ToralChart.align` applies because the quotient action preserves the Levi.
The two points now have the same list. For each tame operator, the
correcting Weyl element from `labelLatticeAction` for the first point
also satisfies the same graded equation for the second point. The
character actions therefore agree for every pair of absolute elements
realizing that operator. This uses the same alignment $w$ throughout.

Normality and surjectivity of restriction to the tame field lift every
operator to an absolute automorphism, and every absolute element gives
an operator by restriction. These two facts give both projections of
the relation. The unramified coordinate detects inertia on both sides by
`tameInertiaCriterion`.

Finally `labelLatticeAction` gives the common orbit mass in both aligned
charts. `reductionMass_trans` removes the chart change on the second
side. Evaluating the defining normalizations of the reduction Haar
measures gives the asserted equality of positive subgroup volumes.
