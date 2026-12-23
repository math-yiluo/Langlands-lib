# Measured source for the principal GL comparison

For a `GLComparison.SchemeModel` the matrix chart identifies the rational
points with the GL group over the coefficient field. This applies both to
`splitModel` and to `unitaryModel`, where the latter chart comes from
restriction of scalars. The chart intertwines the two twists, so surjectivity
and the involution on rational points give `SchemeModel.involutive`.

`SchemeModel.right` transfers unimodularity along the chart. On the matrix
side `TwistedLocalDescent.isMulRightInvariant_generalLinear` applies to Haar
measure for the Borel measurable space. The isomorphism theorem
`QuotientIntegration.isMulRightInvariant_of_continuousMulEquiv` gives right
invariance of the actual pullback `dg` from the packet key. No comparison of
the scalar normalization of `dg` with the matrix Haar measure is needed.

`SchemeModel.ambient` uses `OrbitalMeasures.choose` to give a twisted
transfer source with trivial character. With `SameHaar` for the change of
packet key, `SchemeModel.chart` gives the common coordinates for this source.
`chartOfHaar` uses prescribed centralizer models and neutral Haar measures
instead. Both constructions use `SchemeModel.coordinates` for the compact
volume equalities. Neither asserts that the resulting measures are compatible
with any particular endoscopic matching datum.
