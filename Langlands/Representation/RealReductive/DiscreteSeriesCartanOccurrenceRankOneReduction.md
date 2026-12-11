# Reduction of rank-one elliptic Cartan occurrence

For \(R\) of split rank at most one, the reduction derives
`DiscreteSeriesCartanOccurrenceRankOneStatement` from Harish-Chandra
character regularity, regular-parameter existence on the full slice of
\(({}^0G)^\circ\), nondegenerate limit existence there in split rank at
most one, and the compact Cartan character formula for those limits.
The regular-parameter existence input includes the discrete-series
character formula through `IsDiscreteSeriesOfParameter`.

The proof chooses a differential of the genuine character. The regular
case applies `exists_ellipticCartanDiscreteSeries_of_regularDifferential`
to realize the restricted parameter and lift its nonzero coefficient.
In the singular case,
`exists_ellipticCartanLimit_of_singularDifferential_rankOne` obtains a
local limit with its prescribed numerator. It transports the
nondegenerate limit data to every component conjugate and applies
`exists_induced_ellipticCartanLimit`. This produces the coefficient on
the whole norm-one group and proves invariance of the resulting
representation's Hilbert norm on that group.

Both constructions give trivial split character. The equivalence of
regularity for any two differentials of the same genuine character
gives the regularity implications in the occurrence statement.
