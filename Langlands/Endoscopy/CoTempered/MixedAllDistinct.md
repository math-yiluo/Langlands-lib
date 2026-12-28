# Reusing principal charts in the mixed comparison

`MixedAllDistinct.AllDistinctStatement` is an internal reduction for the smaller mixed member in AGIKMS §7.6(c), especially the two positive families of Lemmas 7.6.1 and 7.6.2. It concerns the principal charts needed to compare the ordered factors at all component labels.

`Used T x y` picks a source and target on the same ordered side at corresponding labels. The label on the source is outside the two distinguished labels, and the source has nonzero degree. Positive sides are included. A negative side is included only if the target is outside the co-tempered family. `Same` compares the source group kind and the multiset of **twisted** source blocks. `Other` removes from `Used` the pairs agreeing in this sense with either distinguished positive source.

Given a tensor catalog and `MixedAllAlign.Aligned`, the statement has two conclusions.

* On `Used` the kind and twisted block multiset of the source determine both keys, even if several component labels give those data. This uses the recovery of the index from a Weil trace in `BlockModels.group_eq`, character determination for semisimple parameters, and the exchange of blocks on aligned sides.
* Fix a row context over the specified lift, a duality and one hatted family. Assume the degree lemma, the mixed shape for its exceptional block, the two principal charts on the whole and truncated families, and transfer towards GL at their source keys. Given `MixedAllCharts.Side` on `Other`, one obtains `Side` on every pair in `Used`. For repeated marked sources the same ordered pair can use the corresponding hatted family again.

The two charts and the input on `Other` remain hypotheses. Equality of untwisted lists across opposite signs is insufficient for this argument because the ordered choices may use different twists.
