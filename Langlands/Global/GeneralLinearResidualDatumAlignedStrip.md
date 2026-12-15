# A regular grouped extension on an aligned chart

`DatumGramContour.HasAlignedStripBounds.exists_regular` combines the chart factorization of `aligned_product_identity` with the analytic argument of `exists_regular_regrouped_strip`. The point of the chart version is that the coefficient identity and bounds are required only on auxiliary discs in the interval plane. This is a derived criterion for applying grouped shifts in the setting of Mœglin and Waldspurger (1989, §III.6).

Fix integer reference tops, a finite set of ordered pairs of distinct intervals, an open domain $U$ and a finite permutation sum. Write $P_1$ for `alignedDenominator` and $Q$ for `alignedPoleProduct`. The first product contains all selected difference-one factors. The second retains the possible poles after cancellation. Assume `HasPermutationCancellation` for the aligned coordinate pairs of differences zero and one.

`HasAlignedStripBounds` requires the discs in the `blockDirection` through the strip to belong to $U$. Their radius is a fixed positive number times the number of factors in $P_1$. On these discs away from $P_1=0$, each term multiplied by $P_1 Q$ must be a Laplace weight times a coefficient of uniformly polynomial growth in the original imaginary centre. This requirement includes the choice of weight index per permutation.

For a smooth compactly supported profile and matching block ranks, the theorem constructs a measurable function $G$, holomorphic on the inverse image of $U$ under `restrictBlocks`. At fixed points of that map in $U$ with $P_1\ne 0$, it agrees with $Q$ times the sum. Its restriction to the strip is an `IsRegularIntervalStrip` function.

The proof uses the restricted product identity and the polynomial excess zero factor to obtain `exists_measurable_restriction`. `restrictBlocks_perturbed` shows that the retraction fixes the points of the auxiliary discs, including the original strip. The slope product from `alignedPairs_transverse` converts the coefficient identity into `HasClearedLaplaceExpansion` on these discs. Its regularity theorem supplies the decay. No termwise holomorphy along the strip is assumed.
