# The cuspidal refinement of an ordered genuine multisegment

For an ordering `d : KPMultisegmentOrdering hn hA K H c D ε r` of a genuine
multisegment, `d.shape` has one block for each segment, of size the segment degree,
and `d.cuspidalShape` has one block for each member of each segment, of size the
rank of the segment's cuspidal base. In Kaplan, Lapid, and Zou, Section 7.1
(p. 1082), the representations attached to a segment `Δ = [a,b]_ρ` are
constituents of the product `ρν_ρ^a × ⋯ × ρν_ρ^b`, induced from the Levi of shape
`(r₀, …, r₀)` in `G_{deg Δ}`; Section 7.2 (p. 1083) takes products of segment
representations over a multisegment, on the Levi of the segment degrees. The
refinement below relates these two shapes for an ordered multisegment.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `cuspidalRefinement d` is the `BlockRefinement` of `d.shape` that splits the
  block of the `i`-th segment by the segment's own uniform shape
  `(d.segments i).val.shape`, with one block of the base rank for each member.
- `flatten_cuspidalRefinement`: flattening `cuspidalRefinement d` gives
  `d.cuspidalShape`, by definition, since both index the fine blocks through
  `finSigmaFinEquiv`.
- `cuts_subset_cuspidalShape`: the cuts of `d.shape` are among the cuts of
  `d.cuspidalShape`, which is `Aubert.cuts_subset_flatten` for this refinement.
  In terms of simple roots, the covered Levi of `d.cuspidalShape` lies in that of
  `d.shape`.
