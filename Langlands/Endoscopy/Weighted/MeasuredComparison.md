# The two unit forms on stable geometric distributions

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.4–8, pp. 303–309 compare the induced endoscopic expression
and the ordinary weighted unit value after transfer. This module gives a
conditional comparison on the geometric subspace of the stable test dual.
It uses the class and orbital conventions of I.5.1, pp. 119–120 and
I.5.4, pp. 129–130 and the measured construction for II.1.2, pp. 185–187
and II.1.5, pp. 194–196.

## Domain and measures

For `H : InducedClasses P`, `transferAt` maps the local stable dual at
`c` into the local ordinary dual at `H.d c`. Indeed, the matching diagrams
give the invariant of every nonzero coefficient. Continuity brings the
nearby ordinary rows into any specified neighborhood of the image class.
Density of the ambient regular locus implies density of the Levi regular
locus. Detection on the latter shows that transfer of tests preserves
local vanishing. Taking annihilators and then sums over classes gives
`transfer_geometric` and hence `geometricTransfer`.

`transferredUnit` evaluates the ordinary unit form on this transferred
distribution. `endoscopicUnit` restricts the sum over induced elliptic
lifts to exactly the same stable geometric subspace. The tower uses the
auxiliary averages with inverse central character, the recursive stable
subtractions and the coefficients of `P.D`. The ambient and auxiliary
ordinary forms use their own Haar coordinates with compact open mass one.
Each `MeasuredForm` uses that ordinary form's measure. The central averages
use the normalized central measures in `Auxiliary`.

## Comparison

A `MeasuredChart` fixes the root coordinates and requires `Nat.card D.I ≤ dim`,
where `D.I` indexes all absolute roots of the based datum, including both
signs. The bound enters separation on the original and intermediate centers.
The chart also supplies the inclusion in the prescribed character set,
the chart pullback on tests and a `MeasuredRows` calculation. The field,
ambient group and twisted point type in these calculations live in one
universe. `MeasuredChart.descent` first obtains the interval tests from
the measured realizations and then uses `BasisIntervals.chartDescent` for
the motion on the given chart. `ClassLift.of_measured` applies this to
the motion on an auxiliary space.

`OrbitalShifts.compare_measured` supplies these ordinary descents and
the character inclusions to `compare_subsets`. The latter uses the
common character bounds, the class germs and the central translations
for the induced comparison. The equivalence of stable geometric and
finite orbital support then gives equality of the linear forms by
extensionality. `PinnedShifts.compare_measured` uses the orbital shifts
constructed from the pinned diagrams.

Both results assume the strongly regular identity on the supplied
induced family. They require characteristic zero, residue characteristic
greater than five, the exponential bounds in that family, the Levi
separation and twisted root restriction statements, the specified
topologies, shifts and measured charts on the original and all auxiliary
spaces. They do not construct these data for every group in II.4.4.
