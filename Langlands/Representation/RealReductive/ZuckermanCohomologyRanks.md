# Relative cohomology and the ranks of the adjacent maps

`cochainDifferential` is the Chevalley–Eilenberg differential from one space of relative cochains to the next. Its rank is the dimension of the next space of coboundaries, since the map factors through the inclusion of cocycles. For finite-dimensional cochain spaces, transposition preserves this rank.

The cochain dimension is the sum of the cohomology dimension and the two adjacent ranks. Thus an upper bound on the cochain dimension by the sum of these ranks implies vanishing. `subsingleton_of_koszul_bounds` applies this observation below the number of matched directions when the cochains have the dimensions of the allowed Koszul levels and the ranks satisfy the matching estimates.

`subsingleton_of_dual_koszul_bounds` uses complementary exterior degree and the transposed maps. For cohomology degree `n` and complementary degree `r`, the transpose of the map from `n - 1` to `n` controls the outgoing indices at `r`. The transpose of the map from `n` to `n + 1` controls the incoming indices there when `r` is positive. Both criteria require the corresponding dimension and rank hypotheses.
