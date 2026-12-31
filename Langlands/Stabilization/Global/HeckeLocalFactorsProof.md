# Producing comparison rows from local intertwiners

`heckeLocalFactors` proves [HeckeLocalFactorsStatement](HeckeLocalFactors.md).
Fix a localization $K$ and compact coordinates $C$ satisfying
`SphericalSupport`, `CoordinateData C` and `LocalOccurrences C`.

For each active label, `K.coordinate` identifies its local coordinates
place by place with those of the global datum. The lemma `simultaneous`
works with a general tuple of coordinates and representations over it.
Function extensionality turns the coordinate identities into one equality
of tuples. Substitution then removes the casts in `insertLabel`. Insertion
now takes the inverse of the product of the specified group isomorphisms
and inserts the resulting tuple into the adelic group.

This is the insertion map in the hypothesis `HeckeIndividualFactorsStatement`.
The global and local expansions give irreducibility. Spherical support gives
global unitarity, and `LocalOccurrences` supplies local unitarity, a nonzero
outside fixed vector and the separate intertwiners. The criterion yields
`OccursAt`, a nonzero continuous multilinear intertwiner for the product
whose values are fixed by the outside units.

In `fromLocal` the continuous coordinate maps with continuous inverses are
homeomorphisms. Hausdorffness, local compactness and second countability
pass from the finite-type affine group points at each completion to the
local models. The calibration and local unitarity hypotheses complete
`LocalProducts`.

Apply `HeckeDiscreteTensorStatement` to the four hypotheses on outside
Haar measure, spherical tensors, pure tensors and spherical copies. Its
first conclusion applied to `LocalProducts C` and spherical support gives
a tensor model $T$ with $T.C = C$.

For any marking and its `RowData`, choose a matching target test $g$ for
each local source test $f$ by `separate`. The `transfer` and `stable`
identities express both evaluations on the restricted row as restrictions
of the local evaluations. The equality for $f$ and $g$ therefore gives the
second equality in `RowModels.localMatch`, with the same $g$ witnessing
both. The block, twist, stable, standard and cuspidal data complete the
row model $R$. Its tensor field is $T$, so $T.C = C$ gives `R.tensor.C = C`.
