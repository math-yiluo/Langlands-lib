# The full intervals of a paired Levi

The paired splitting in C. Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, arXiv:2611.26750v1, §17, compares smaller paired
Levis in common coordinates. This module constructs those indices and the
comparison of stable splitting coefficients from a single Levi pair $M$,
first-side `LeviDirections`, and an invariant first-side metric.

`LeviDirections.iff_cuts` characterizes Levi directions by an invariant cut
for the Levi and an invariant cut with no zero root. The latter comes from
extending the Levi chamber by a large multiple of a cutting cocharacter.
As both cuts transport, `PairedCut.directions_iff` identifies the two
chamber hypotheses.

`PairedCut.iso` is the order isomorphism of all invariant cuts above the two
Levis. Its forward map takes preimages of root sets along the signed root
matching. Its inverse takes images. `PairedCut.cut_iff` ensures both are
invariant cuts and `PairedCut.second` identifies the lower endpoints.
`PairedCut.interval` uses the first interval as the common index set, with
paired Levis from `PairedCut.pair` and integral bases from
`PairedInterval.ofDirections`. The projections are the first root set and
the root set of the corresponding second index.

`PairedCut.flat₂` identifies the two fixed flats in the transported frame.
By `PairedInterval.compare_fixed`, `PairedCut.compare` gives
$$
 e_1(L,U,W)\,c(U)c(W)=c(L)\,e_2(L,U,W)
$$
for all three indices, where $c$ is `pairedScalar` relative to $M$. The
identity includes pairs with vanishing determinant. No assumption of
complementarity is needed as input.
