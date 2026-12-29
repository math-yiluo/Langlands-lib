# The ordinary germ from limits on two centers

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–187 and II.1.5, pp. 194–196 give the limiting
prescription. The comparison on successive Levi intervals follows the
organization of II.1.7, pp. 199–203. Its use here is to supply the
ordinary germ for the comparison in II.4.5–8, pp. 304–309.

## Data at the two centers

Fix an invariant cut, the basis of its fixed central lattice and a row
of ordinary forms with parabolic induction maps. `IntervalLimits` uses
one family of point measures on the starting Levi. The corresponding
point distributions generate the row. For each upper endpoint \(H\),
one family of shifted integrals builds the whole ordinary form at \(H\)
using `ShiftedIntegrals.Builds`. `OnMeasure` checks the signed
coefficients at a measured point and requires the two computations of
the shifted integrals on a common height orbit. The second computation
uses the translated point distribution induced to each Levi up to \(H\).

For each \(L\) strictly above the starting Levi with \(L\le H\),
`Stages.InducedLimits` uses a basis of the center at \(L\), induction
in stages, and one construction of the ordinary form from \(L\) to \(H\)
shared by all source points. It includes the centralizer root comparison,
the moving point formulas and slice motions. On the induced orbit it
requires a parabolic presentation as in `IntervalPresentation`. For
each contributing rational orbit one selected point value suffices.
This value must be represented by a point satisfying `OnMeasure` with
the restricted root list and the translations on the center at \(L\).
The point measures used in this selection can depend on the source
point and can differ from the measures used to build the form.

## Proof and scope

`OnMeasure.normalized` uses proportionality of point distributions,
the two integral formulas and the linear construction to compute the
unshifted unit value. `InducedLimits.tests` applies this calculation
inside the test for detection on the induced orbit. A test vanishing
at all the normalized values vanishes at the selected values, so the
parabolic formula gives vanishing at the original point. The moving
pairs and slices come from the point formulas and the slice motions.

`IntervalLimits.original` and `induced` use separation of constants
on the respective centers. `descent` applies `descent_of_intervals`,
giving `UnitDescent` and the logarithmic expansion on all geometric
distributions with constant term equal to the ordinary unshifted unit
value. `chart` supplies the same data to `IntervalChart` under a test
pullback formula, an identification of the ambient form and a bound
on the character list.

The construction assumes the geometric presentations, unitarity, the
Levi separation statement and its field and size bounds. The descent
also uses the motion on tests and classes and the twisted root
restriction statement. It does not establish these group-specific
hypotheses or the stable comparison itself.
