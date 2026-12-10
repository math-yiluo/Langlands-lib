# Arrangements of segment members into runs

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunArrangement`.

This module sets up the bookkeeping of the surjectivity argument of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.8, Lemma (ii). There are `m` segments; segment `i` has
the members `j = 0, …, k i`, each a copy of a block `π i` of `GL_{n i + 1}`. An *item*
(a *segment run*) `(i, lo, hi)` is the run of members `lo, …, hi` of segment `i`; the modules
`SegmentRun…` carry out the argument over arrangements of such runs. An *arrangement* is a list of
items in which every member of every segment occurs exactly once (`IsArrangement`). Inside an
item the members are listed in increasing order of exponents: position `r` holds member
`hi − r`.

## Declarations

- `itemLen`: the number `hi + 1 − lo` of members of an item; `itemLen_pos`: it is positive in
  an arrangement.
- `memberMap`, `IsArrangement`: the member at position `r` of item `g`; an arrangement is a
  list of valid items (`lo ≤ hi ≤ k i`) on which `memberMap` is a bijection onto the members.
- `memberEquiv` (with `memberEquiv_fst`, `memberEquiv_snd`): the bijection between the
  positions of an arrangement and the segment positions `Σ i, Fin (k i + 1)`.
- `arrShape`, `itemShape`, `arrRefinement`: the coarse shape with one block of size
  `itemLen x · (n i + 1)` per item, and its refinement of every item into its members.
- `arrPosition`, `flatten_arrShape_length`: the positions of the flattened arrangement as
  segment positions.
- `permutedShape_segment_eq_arr`: permuting the segment shape so that the member at every
  position is the member of the arrangement there gives the flattened arrangement shape.
- `itemBlocks`, `arrBlocks`: the members of an item, all equal to `π i`, as blocks.
- `itemSourceOffsets`: the real offsets `(hi − lo)/2 − r` of the members of an item from its
  centre, in decreasing order (the order of a segment); `arrSourceOffsets` for every item;
  `arrOffsets`: their reversal, in increasing order.
- `arrCentre`: the centre `t i + k i/2 − (lo + hi)/2` of every item as a function of the
  segment parameters `t`.
- `flattened_arrBlocks_heq`, `flat_arrParameter_heq`: the flattened item blocks and the
  flattened parameter `arrCentre t + arrOffsets` are the segment blocks and the segment
  parameter permuted to the order of the arrangement.
