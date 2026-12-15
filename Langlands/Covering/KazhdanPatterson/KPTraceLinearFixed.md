# Ordinary spherical invariance of the tensor operator

`kpTraceLinearFixed V T` says that every vector in the image of the canonical operator $T$ is fixed by the spherical subgroup at every finite place outside $V$. This is the ordinary invariance condition in `tensorCentralIsolation`.

`kpTraceLinearOperator.fixed` deduces this condition for a split and centrally cut tensor operator when the factors outside $V$ are scalar multiples of `kpTraceLinearTailUnit`. At a given place `kpTraceLinearCoordinate.integral` transports membership of the spherical subgroup through the change of completion. The criterion `FiniteAdelicGL.localIntegral_eq_sphericalSubgroup` tests the entries of the matrix and its inverse, and `adicComparison_mem_integers_iff` and `mem_kpNumberFieldIntegralRings_iff_norm` compare the two integer rings.

Left translation of the tensor by the corresponding single component preserves each factor. `kpTraceNormalizedSplit_translate` descends the translation through the split average, and centrality moves it through the cutoff. `kpTraceLinearOperator.left` then moves the isometric action through the integral and uses left Haar invariance. Finally `kpTraceLinearAction.split` identifies that action with the canonical local action.
