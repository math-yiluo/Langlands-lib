# From each regular orbit to the whole regular space

`twistedRegularSpan` proves
[`TwistedRegularSpanStatement`](TwistedRegularSpan.md). The proof
assumes [orbit transport](Weighted/OrbitTransportStatement.md),
[the character criterion](Weighted/OrbitCharacterStatement.md) and
[the measured point presentation](TwistedGeometric.md) on the Levi.
It uses the generation clause of the presentation for distributions
carried by finitely many rational orbits.

For a regular point \(p\), `semisimpleOrbitProper` makes the orbit
map on the quotient by the neutral centralizer proper. Lifting
cosets to representatives identifies its closed range with
`pointOrbit M p.val`. Thus a finite union of the orbits in a regular
carrying set is already closed. The same holds for the empty union.

The normalized evaluation at \(p\) is carried by this one orbit.
Indeed, if the representative test vanishes there, every value of the
descended weighted integrand vanishes. The point presentation now
puts the evaluation in the span of the generators on that orbit.
By `OrbitTransportLaws` this span is contained in the line generated
by the measured generator at \(p\).

If the generator is zero, it belongs to the span of regular
evaluations immediately. Otherwise `OrbitCharacterLaws` makes the
character trivial on the full rational centralizer.
`orbitalInterpolation` applies to the singleton, since the orbit map
is proper and the regular discriminant is nonzero. The resulting test
has normalized integral one. Thus the scalar expressing the
evaluation in terms of the generator can be inverted. Transport then
puts every generator on the orbit in the span of regular evaluations.

Applying generation on the finite union gives one inclusion of the
claimed span identity. `sourceStabilityLaws` gives the other by
membership of each regular evaluation. Both inclusions hold inside
`sourceGeom M`, with membership of a form in `regularGeom L` tested
on its underlying distribution.

For the comparison criterion, `sourceStabilityLaws` identifies
agreement with both Haar lines with equality of the two invariant
integrals on `regularGeom L`. Evaluating that equality on each
normalized evaluation gives `regularRow C = 0`, since this row is
the endoscopic integral minus the ordinary one. Conversely, vanishing
of the row gives equality on the generators, hence on their span by
induction using linearity.

The same induction gives `OnRegular` for every measured pair. For
any invariant family the proper row comparisons extend as equalities
of forms. For each fixed compact test, both identifications at the
top extend as scalar equalities, with the test transported by `R.top`
and then included in the almost compact quotient. This last argument
uses the endpoint identities of the pair independently of whether
`regularRow C` vanishes.
