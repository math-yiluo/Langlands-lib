# From projected charts to the stable unit identity

The construction follows the comparison of strongly regular and stable
geometric distributions in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.4.4–8, pp. 303–309. The ordinary orbital
formulas and descent are motivated by I.5.1, pp. 119–120, II.1.2,
pp. 185–187, II.1.5, pp. 194–196, II.1.7, pp. 199–203, and II.4.1,
pp. 300–301. The dimension hypothesis is motivated by I.6.1 (Hyp), p. 157.
The constructions of intervals and matched sequences are derived.

## Descent on one chart

`ProjectedRows.arcIntervals` takes projected orbital formulas with the
selected measured representatives and the motion on the chart. At the
original Levi, `presents` followed by normalization recovers the unshifted
value. At a proper intermediate Levi, `ProjectedInduction.tests` uses
only the points needed in the induced distribution. Both normalizations
use the same bound on the absolute root count to separate constant terms
on the respective centers.

`ProjectedRows.chartDescent_of_bound` identifies the two actions on raw
tests by the injective chart and applies the transport and descent of
`IntervalArcs`. This step assumes `TwistedRootRestrictionStatement` for
the centralizer coefficients. `ProjectedChart.descent_of_bound` and
`AuxiliaryRows.ClassLift.of_projected_bound` apply it to the chart and
to a lifted chart, respectively.

## The comparison

`OrbitalShifts.projectedFamily` collects these results for the ordinary
form and all the auxiliary forms of the tower. Each chart has its own
roots, contained in the common arrangement on its side. The topology
on the ordinary Levi uses closedness of the centralizer. The auxiliary
calculations use the motions of the given class lifts.

`PinnedShifts.eq_iff_regular_of_projected_bound` identifies equality of the
linear forms on stable geometric distributions with equality of the two
sums at each ambient regular index. `PinnedShifts.compare_projected` applies
the forward extension to any stable distribution $\delta$ of finite orbital
support. Its transfer has finite orbital support and

$$r^{\mathcal E}(\delta)=r({}^t T\delta).$$

The maps and measures are those of the given induced datum. The argument
passes from pinned to orbital shifts and uses `OrbitalArcs` with the
projected family. In addition to the dimension bound, the matched sequences
require closure of the common source arrangement under negation when the
residue characteristic is at most five. The field has characteristic zero.
The induced data, class hypotheses, pinned shifts, projected charts and
twisted root restriction formula remain inputs. Realization of these inputs
for a given group is separate from this implication.
