# Original and induced measured rows

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–187, II.1.5, pp. 194–196 and II.1.7,
pp. 199–203 use a sum over Levi subgroups, extension by linearity and
induction through intermediate Levis. This module connects the measured
construction of the ordinary unit form to the two levels of that
calculation in `BasisDescent`.

## The initial center

`MeasuredRows` uses one source basis from `OrbitalBasis` as the generators
of the row. For each upper endpoint the ordinary form has a measured
realization. Its basis distributions agree with the source basis, and
`MeasuredForm.Presents` supplies root grouping, deformation charts and
ordinary integral formulas on the shifted orbits for the original list.
These formulas specify the values after translation and induction into
each Levi of the interval.

## An intermediate center

`Stages.MeasuredInduction` fixes a positive lower endpoint and one
measured realization of its form for the given upper endpoint. This
realization and its basis are shared by all source orbits. The restricted
list, the centralizer root data, the scale function and the selection of
induced basis elements may depend on the source orbit. Only the selected
basis elements require a `Presents` calculation for this source. The
`OnInducedOrbits` hypothesis concerns the image of that selection in the
distribution space, with the parabolic and radical hypotheses of
`IntervalPresentation`.

`MeasuredInduction.tests` uses `PointRows` over moving classes and
`SliceMotions` for the simultaneous pairs and slices. These remain
geometric inputs, including the point formulas on the moving fibers.
For detection it takes a test vanishing on all admissible points and
applies `OnInducedOrbits.detected`. Membership in the selected image gives
an equality with a basis distribution. Substitution and
`Presents.normalized` give admissibility, so the test vanishes as needed.
The test identity follows from `detected_value_iff`.

## Constant term

In characteristic zero `MeasuredRows.intervals` applies separation for
the original and intermediate centers under the exponential, dimension
and residue characteristic bounds. It obtains the normalized original
values on the common basis and the induced tests just described.
`MeasuredRows.descent` uses these `BasisIntervals`, the motion of classes
and the twisted root restriction hypothesis. It gives `UnitDescent` and
a logarithmic germ on every geometric distribution with the actual
unshifted ambient value as constant term. This is a conditional ordinary
calculation. It assumes the measured realizations and does not compare
the result with transfer.
