# Restriction and extension of the stable unit identity

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.4–8, pp. 303–309, pass from a comparison at strongly
regular points to a comparison on stable geometric distributions.
This module proves a conditional equivalence, using the stable geometric
subspace and the two linear forms of [MeasuredComparison](MeasuredComparison.md).
The orbital calculations refer to I.5.1, pp. 119–120, II.1.2, pp. 185–187,
II.1.5, pp. 194–196 and II.4.1, pp. 300–301.

## Restriction

For `H : InducedClasses P`, `H.regularPoint j` is evaluation at an index
in the ambient regular locus. A test vanishing near the class of the
index vanishes at the index itself, so evaluation belongs to the local
annihilator and hence to the geometric subspace. In characteristic zero,
`regular_values` applies `inducedRegular` to the singleton family with
member `P`. It identifies the endoscopic form and the transferred form
separately with the corresponding regular sums. This uses exactly the
same lifts, stable recursion, transfer and unit forms. Thus
`regular_of_eq` restricts equality of the linear forms to the scalar
identity without any additional germ hypotheses.

## Extension

Assume also that the residue characteristic exceeds five. Given the
local class germs and the shifts, `eq_iff_regular` proves the converse
by applying `inducedExtension` to that same singleton family. Membership
in the geometric subspace gives finite orbital support. The resulting
equality on each distribution gives equality of linear forms.
`family_iff` assembles these equivalences over any supplied family of
induced data equipped with germs and shifts.

## Construction from projected test formulas

A `ProjectedChart` supplies root coordinates and induction in stages
as in [ProjectedRows](ProjectedRows.md), including the measured forms,
point formulas and face data on the contributing orbits. It identifies
the top ordinary form with the specified form and uses the test
pullback for the specified central action. All the root characters of
the chart must belong to the prescribed character set. The number of
absolute roots of its based datum, counting both signs, is bounded by
`dim`. The field, ambient group and twisted point space here have the
same universe level.

Given `LeviSeparationStatement`, `TwistedRootRestrictionStatement` and
the exponential bound, `ProjectedChart.descent` applies
`ProjectedRows.chartDescent` to the motion on the regular indices.
`ClassLift.of_projected` gets this motion from the auxiliary orbit data.
For `OrbitalShifts.projected`, the ambient Levi is closed as a
centralizer. It inherits local compactness and second countability,
so the rational class motion supplies the original translation.
`OrbitalShifts.common` then combines the original and auxiliary descents
with the two character inclusions to give both the local germs and the
induced shifts. This step is independent of the scalar identity.

Finally `PinnedShifts.eq_iff_regular_of_projected` uses the orbital data
from the pinned diagrams and applies `eq_iff_regular`. It assumes the
induced regular datum with its bounds, the indicated topologies, pinned
shifts, both root statements and projected charts for the original form
and every auxiliary node. It does not establish the existence of such
realizations for all groups in II.4.4.
