# Unitary elliptic Cartan occurrence in split rank at most one

`RealReductiveGroup.HasUnitaryEllipticOccurrence` states that every genuine
character of an elliptic Cartan cover with no negative imaginary stabilizer
has a nonzero coefficient in a discrete-series character or in a nondegenerate
limit character whose given Hilbert norm is invariant under the norm-one group.

`RealReductiveGroup.hasUnitaryEllipticOccurrence_of_rankOneExistence` proves
this property in split rank at most one, with trivial split character in both
cases. It obtains the differential of the genuine character. For a regular
differential it uses `exists_ellipticCartanDiscreteSeries_of_regularDifferential`.
For a singular differential it uses
`exists_ellipticCartanLimit_of_singularDifferential_rankOne` with the compact
Cartan formula `limitOfDiscreteSeriesCompactCartanCharacterRankOne`, retaining
the norm-one unitarity conclusion. Character regularity and the existence of
the local discrete series and limits on the identity component of the
norm-one group are hypotheses.

This is the occurrence input for the ambient elliptic Cartan in
`cartanFourierCoefficientRankOne_of_ellipticCharacterData`. The construction
combines the regular and singular cases of
`discreteSeriesCartanOccurrenceRankOneReduction` in the form required by that
Fourier reduction.
