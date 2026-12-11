# Normalized coefficient expansions from logarithmic series

`exists_of_absoluteLogarithmicSliceSeries` takes an absolutely summable mixed
logarithmic series, real split coordinates, and a family of complex linear
functionals. It constructs a normalized scalar coefficient expansion for the
evaluations of the series. In the split coordinates the support lies in
finitely many natural shifts of the root-coordinate weights.

The polynomial factor of each term comes from `CoefficientLogarithmicTerms`.
The degree is bounded by the maximum over the finite central and root blocks.
Within a fixed block the natural root shifts give distinct weights, since the
coordinates form a linear equivalence. Each weight therefore has a finite
fiber even when different blocks meet.

A continuous linear functional preserves each block sum. The operator norm
bounds the corresponding absolute scalar sums. Summing the finitely many
central blocks and then grouping equal weights gives the asserted expansion.
