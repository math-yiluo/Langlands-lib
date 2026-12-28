# Ordinary germs from parabolic charts on the Levi intervals

The ordinary descent in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.7, pp. 199–203, compares
shifts on two centers and expands the distribution induced to the
intermediate Levi on the induced orbit. This module supplies the
pair, slice and test conditions in `IntervalDescent` from the
corresponding point and parabolic formulas. The ordinary germ enters
the comparison of II.4.5–8, pp. 304–309.

## Which point integrals suffice

`ConstantTermRows.OnInducedOrbits` fixes a source point integral, a
family of target point integrals and a selected set of target values.
The source quotient measure and the radical and compact measures are
s-finite. A parabolic chart presents the constant term on the test
quotients with the character and measure conventions of
`ParabolicInductionIntegral`. The source action at the point is by
twisted conjugates, and ambient twisted conjugation preserves the
target action orbits.

The selected values must include one representative of each relevant
rational orbit in an invariant subset of the induced class fiber. That
subset must contain the images of a principal open of the radical at
the given point in the sense of `RadicalOpen`. The coefficient space
of the radical coordinates uses the local field universe.

`OnInducedOrbits.detected` obtains almost everywhere membership in
the subset from `ae_inducedPoint`. The product integral for the
normalized parabolic test gives concentration of the induced value.
Localization puts the value in the geometric dual of the induced
fiber. `span_of_representatives` then gives the span of the selected
values. The point detection criterion identifies this membership
with vanishing against the required tests.

## The two centers

`Stages.IntervalPresentation` has the upper root comparison and
the intermediate coefficients of `Stages.IntervalTests`. Its other
data enter `IntervalPresentation.tests` as follows.

* On the first center, `PointRows.interval` identifies the induced
  pair with the point values in the weighted parabolic face formulas.
* On the intermediate center, `SliceMotions.slices` supplies simultaneous
  equisingular slices for all the terms from the intermediate Levi
  up to the endpoint.
* On the unshifted induced fiber, selection uses `intervalPoints`.
  These are the point values admitting the normalized ordinary
  formulas with the indicated restricted root list. Detection above
  gives precisely the required identity on tests before quotienting.

`descent_of_presentations` uses these interval tests in
`descent_of_intervals`. It gives `UnitDescent` and the expansion of
the ordinary form on the geometric span, with the unshifted value as
constant. It assumes the original point normalizations, generation by
the given measures, the indicated presentations on all proper intervals,
the translation and unitary character conditions, `LeviSeparationStatement`
and `TwistedRootRestrictionStatement`. The characteristic zero, exponential
bound, root index bound and residue characteristic greater than five
are retained. The normalization inputs include the identification of
the unshifted point values with the limits in `RootList.Normalized`.
