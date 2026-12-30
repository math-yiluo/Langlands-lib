# Measures for the mixed level tests

This auxiliary result concerns level tests as in Arthur, *A stable trace
formula I*, §3, pp. 38–39, used in the comparison in §6, pp. 88–89,
(6.6). It supplies the topological and measure hypotheses of
`KernelRank.mixed_realization`.

For a level \(V\), write an adelic point as \((x_V,x^V)\) under
`placesDecomposition`. Near the identity, \(x^V\) belongs to the specified
open compact subgroup. Its height is zero by compactness. Thus membership
in the global central height domain agrees there with membership of
\(x_V\) in the local height domain (`domain_near_one`). Level measures
include local compactness of this local subgroup, which makes it closed
in the Hausdorff level group. Its pullback is closed and agrees near one
with the global subgroup. Local closedness there implies closedness of the
global subgroup (`domain_closed`).

For a connected reductive group, `Level.exists_haar` now supplies a
bi-invariant Haar measure on the local domain. Haar uniqueness up to a
scalar gives right invariance for the specified left Haar measure.
`inversion` deduces invariance under inversion. On the global central
height kernel, centrality turns the given right invariance into left
invariance. This kernel is closed and second countable. Finiteness on
compacts and nonvanishing of the measure therefore make it Haar
(`central_haar`).

`LevelModel` specifies local real reductive realizations, compact open
subgroups at finite places, inclusion of all infinite places in the level
and compatibility with the infinite compact. It requires nonvanishing of
the global central measure and admissibility for the specified subgroup
for each unitary class with the given central character. For a smooth
connected reductive group with specified relative dimension,
`LevelModel.realization` supplies the mixed kernels for any level measures.
The construction imposes no additional normalization on those measures.
