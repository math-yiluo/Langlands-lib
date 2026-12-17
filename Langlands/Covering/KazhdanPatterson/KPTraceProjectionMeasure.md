# Haar measure on the cover modulo positive scalars

`KPTraceCoverData.ProjectionMeasure δ μ` says that μ is two-sided Haar on the covering group modulo the lifted positive scalars and that the norm-one projection pushes μ to δ. This is the normalization used in `MatchedPowers.comparison`.

`exists_projectionMeasure` constructs such a measure for each two-sided Haar measure δ on the determinant norm-one group. The topology from `tensorTopology` gives locally compact second countable Hausdorff groups. The projection is an open quotient map and is proper, so its kernel is compact. By `isMulRightInvariant_of_openMap_compact_ker`, every left Haar measure upstairs is right invariant as well. Starting with the default Haar measure μ, `kpTraceProjection_haar` gives Haar measure downstairs. Multiply μ by the positive Haar scalar factor of δ relative to its pushforward. Pushforward respects scaling, so Haar uniqueness gives the required equality.
