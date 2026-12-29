# Specializing the smaller conclusions on residual ordered pairs

`criticalProjection` first rewrites an arbitrary key using its field
equality. Its two character relations are the corresponding projections
of the all-parameter conclusion in `Below`. This gives the residual
single-pair relation directly.

For an allowed length other than one, take the cuts and reference
chart from `ResidualCharts`. By `localFactors` the ordered factor
degrees add up to the degree of the residual key. Both are therefore
strictly below the ambient degree, even if one factor has the full
residual degree. Take ECR1 on each factor and ECR2 on the residual key
and apply `KernelRows.tensorRelation` with the given geometry and
generation. This argument needs no noncentrality test.

Finally, specialize the restricted comparison at the given site, row
and membership proof. Its last conjunct supplies the combined case
input to the projected comparison.
