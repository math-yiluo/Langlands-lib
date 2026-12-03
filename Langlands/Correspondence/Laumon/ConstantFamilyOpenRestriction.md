# Open restriction of strict-chart specialization for constant families

`exists_constantFamily_map` uses the universal property of a pullback to compare two
Cartesian presentations of constant families over a common base. The square with the
projections to the original schemes is Cartesian by pullback cancellation.

`isIso_map_chartSpecialization_pullback_iff` applies open exchange to a pullback complex
and identifies the two composite pullbacks around the square of charts and original schemes.
The comparison uses `ChartSpecializationRestriction`, which implements the exchange of
SGA 7 XIII, (2.1.7.2), and naturality in the input complex.
