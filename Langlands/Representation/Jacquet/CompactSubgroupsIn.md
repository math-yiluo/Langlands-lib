# Compact subgroups inside an ambient subgroup

For a subgroup `U` of a group `G` with a topology, `Jacquet.CompactSubgroupIn U`
indexes the subgroups `K` of `G` such that `K ≤ U` and `K` is compact as a
subset of `G`. Keeping the original ambient group allows a representation of
`G` to be averaged directly at each index.

The lemmas assume every compact subset of `U` in its subspace topology lies
in a compact subgroup of `U`. This is the condition used in
`Jacquet.Localization.IsLimitOfCompactSubgroups`. The construction is internal
and uses only compactness and the subgroup inclusion.

`exists_compactSubgroupIn_superset` takes a compact subset of `G` contained in
`U`. Its preimage in `U` is compact since the image of that preimage is the
original compact subset. Take a compact subgroup of `U` containing this
preimage and map the subgroup into `G` by inclusion. Its image is compact by
continuity, lies in `U`, and contains the given subset.

`isDirectedCover_compactSubgroupIn` applies this argument to the union of two
compact subgroups to obtain directedness and to singletons for coverage.
It requires neither openness of the subgroups nor closedness of `U`.
