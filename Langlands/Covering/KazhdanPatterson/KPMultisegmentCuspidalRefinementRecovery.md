# Cuspidal refinement recovery

`HasKPWeakCuspidalRank` says that every class in every weak cuspidal support of a
genuine representation has a specified rank. Weak cuspidal classes record this
rank in their first projection. For a segment socle with irreducible
quasicuspidal base, `IsKPSegmentSocle.hasKPWeakCuspidalRank` takes the rank of the
base. Its proof identifies the support with the multiset of segment members,
each of which has the same rank, using the weak support equality in
`KPSegmentCosocleHeadSupport`. The signed segment formulation permits either
direction of the segment.

`eq_refinement_of_refinedCoveredInduction` considers two refinements `S` and `R`
of the same positive-rank block shape. Each block factor of the coarse
metaplectic tensor product is irreducible and has weak cuspidal support of a
single prescribed positive rank. In `R`, all the subblocks of a given coarse
block have that prescribed size. A nonzero map from the tensor product to
relative induction of an irreducible quasicuspidal representation for `S`
forces `S = R`. The comparison data have trivial cochains.

The proof applies `isKPWeakCuspidalSupport_of_refinedCoveredInduction` to get
weak cuspidal supports of the coarse factors from the rows of `S`. In each row
the rank of the class supplied by a subblock is precisely its size. The
prescribed rank therefore gives every size in the row. The total size of the
coarse block and the common positive subblock size determine the block shape
by `blockShape_eq_of_size_eq`.

This is a consequence of the weak cuspidal support and relative induction
formulations for metaplectic tensor products. The source setting is
Kaplan, Lapid, and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, the weak support and Jacquet arguments preceding Theorem 7.5.
