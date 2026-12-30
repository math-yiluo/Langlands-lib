# Descent on the orbits occurring in induction

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–187 and II.1.5, pp. 194–196, construct
weighted distributions using translates in general position. The
descent calculation in II.4.1, pp. 300–301 and the germ comparison in
II.4.6–8, pp. 305–309, require compatible ordinary values at several
levels. This module gives a conditional construction of the ordinary
expansion from orbital test formulas and charts.

## The original center

`ProjectedRows` assumes unitary characters and uses the range of a
measured rational orbit basis as generators. The measured forms for
the upper endpoints $H$ all use these same basis distributions. For
each source orbit, `RootCharts` supplies the grouping of its root list
and the deformation charts. The shifts act on points and pull back the
orbital tests. For each $H$ and representative there is one family of
target distributions indexed by shifts and intermediate Levis $R$.
For each $R$ between the bottom and $H$, the following data are required
eventually along the general positions at the identity.

* An `EquisingularPoint` chart represents the target distribution
  by an orbital integral in the scale of parabolic induction.
* `AtShift` supplies a [projected test formula](ProjectedOrbit.md) for
  the same distribution. It has the face data for every lower $B' ≤ R$.

`ProjectedRows.presents` uses `induce_eq` and the agreement of the row
with the constant term maps. `ordinaryAt` specializes the projected
formula to the unit, supplying the last part of `MeasuredForm.Presents`.

`ProjectedRows.moving` intersects the neighborhoods for $R$ and $B'$.
It identifies both induced distributions by their point formulas and
uses `ProjectedRow.pair` for the face calculation. There are only
finitely many relevant rational orbits over the fixed label.
Intersecting over them allows `Motion.hasValues` from
[OrbitClassMotion](OrbitClassMotion.md) to transport coverage to the
whole moving fiber. Finiteness of the Levi indices gives a common
neighborhood for all the required pairs.

## The intermediate centers

For each $\bot < L ≤ H$, choose coordinates for the new center and
induction in stages. `Stages.ProjectedInduction` assumes a measured form
on this interval, centralizer root data at $H$ and slice motions.
For each source basis distribution, the charts and shifted test formulas
are required only on the [finite support](MeasuredSelection.md) of its
image in the orbital basis at $L$. At a generic translate the point
formula identifies the induced distribution, and the projected test
formula gives its ordinary value. Here the projection calculation
requires no further face data.

`Stages.ProjectedInduction.tests` normalizes these values by
`Presents.normalized` and applies `detected_of_support` and
`detected_value_iff` to get the test condition of `IntervalTests`.
The moving pairs suffice since a nonzero determinant forces $B' ≤ R$.
`SliceMotions.slices` gives the simultaneous slice condition.

## Expansion

Assume characteristic zero, residue characteristic greater than five,
the exponential bound with parameters `rank` and `dim`, and
`Nat.card D.I ≤ dim` for the full absolute root index. Given
`LeviSeparationStatement`, `intervals` obtains separation on each center
and produces `BasisIntervals` by the two calculations above. It uses
a motion with the prescribed labels, group homomorphism and test action.
`descent` also assumes `TwistedRootRestrictionStatement` and takes the
motion of the given translations. Applying `descent_of_basic_intervals`
gives unit descent and a logarithmic expansion for each geometric
distribution, with the unshifted unit value as its constant term.
`chartDescent` allows another indexing of translations with the same
test pullback, using injectivity of the chart to identify test maps.
These conclusions depend on the stated charts, root hypotheses and
orbital formulas. The module does not construct them for every group.
