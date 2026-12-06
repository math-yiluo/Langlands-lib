# The unipotent subgroup of an unramified chart

The diagonal projection sends a point of the chart Borel to its diagonal part
with its original multiplier. `chartUnipotent` is the kernel of this projection
viewed in the local similitude group `LocalPoints σ p`.

Given a chart `c : UnramifiedChart σ p n`, the statement takes positive rank
`0 < n` and unramifiedness `IsUnramifiedAt p K` as separate hypotheses.
`ChartUnipotentStatement` characterizes the kernel by upper unitriangular
coordinates and multiplier one. The kernel is closed, and its intersection
with the chart level is compact and open in the kernel. In the quotient of
`LocalPoints σ p` consisting of cosets of the form `g c.level`, the image of the
kernel is the zero slice of the Iwasawa valuation.

The characterization comes from the diagonal projection formula. The compact
open intersection follows from the coordinate equations and
`ChartLevelCompactOpenStatement`. The zero slice comes from `chartValuation` and
`torusValAux_spec`. A Borel representative of valuation zero has its diagonal
part in the level, so removing that part preserves its level coset.
