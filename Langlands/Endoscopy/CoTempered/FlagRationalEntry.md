# Rational parabolics on a common Levi

For the intertwining comparison in AGIKMS, Theorem 6.5.1, one can place the six arrows in a family with additional parabolics. `FlagCompact.Presented a j Q` specifies what is needed from a target in this larger family. There is a rational root presentation with split component map \(a\), composite Levi embedding \(j\), and parabolic and radical having exactly the point subgroups of \(Q\). No comparison of block orders is required.

`Presented.cover` applies contraction to the radical of the presentation. `Presented.geometry` identifies the two point subgroups and uses the closedness, continuous projection and Iwasawa factorization from `PointFlags` for the common compact open subgroup.

Fix a source root presentation in a connected reductive group and an admissible finite-length smooth representation of its Levi point subgroup. Assume the rational characters pair diagonally with the block cocharacters, with nonzero diagonal entries, and the latter span up to finite index. For each presented target, `FlagCompact.admitsRegion` uses its canonical opposite and `BlockOrders.mixedRegion` to find an open full convergence and rationality region meeting the mixed twists. Pull the region back to the chosen list of norms using `Valuations.rational_kernel` and `FullRegion.restrict`. The mixed point remains in the preimage by the definition of `Valuations.onLevi`.

`FlagCompact.entry` now applies `Series.entry_of_region` with the entire rational twists, the two covers and any positive compact orbit mass. The resulting meromorphic pair represents the unnormalized integral on a nonempty open set which may depend on the pair.
