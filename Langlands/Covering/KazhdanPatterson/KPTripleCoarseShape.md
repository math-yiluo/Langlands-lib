# The three-block shape \((pd, qd, rd)\) refined into \(p+q+r\) blocks of size \(d\)

The three-factor analogue of module `KPPairCoarseShape`.

- `ofTriple_index_zero_val`, `ofTriple_index_one_val`, `ofTriple_index_two_val` and
  `blockIndex_ofTriple_of_lt`, `blockIndex_ofTriple_of_mid`, `blockIndex_ofTriple_of_ge`: the
  coordinates of the three blocks of `BlockShape.ofTriple A B C` are \([0,A)\), \([A,A+B)\) and
  \([A+B,A+B+C)\).
- `kpTripleCoarseShape`: the shape \((pd, qd, rd)\) of \(\mathrm{GL}_{(p+q+r)d}\), with
  `kpTriple_rank_sum`; `kpTripleCoarseRefinement`: its refinement into uniform shapes with \(p\),
  \(q\) and \(r\) blocks of size \(d\), with `kpTripleCoarseRefinement_length_pos`,
  `kpTripleCoarseRefinement_size`.
- `kpTripleCoarse_flatten_length`, `kpTripleCoarse_flatten_size`, `kpTripleCoarse_flatten_eq`:
  flattening gives the uniform shape with \(p+q+r\) blocks; `kpTripleCoarse_flattenIndex_zero`,
  `kpTripleCoarse_flattenIndex_one`, `kpTripleCoarse_flattenIndex_two`: the flattened indices are \(j\), \(p+j\), \(p+q+j\).
- `IsKPUniformBlockShuffle.triple_lt`: a block shuffle for the triple shape preserves the order of
  two uniform blocks lying in the same coarse block.
- `kpTripleFineFamily` with `heq_kpTripleFineFamily`, `heq_kpTripleFineFamily_uniform` and
  `heq_nested_kpTripleFineFamily_zero`, `heq_nested_kpTripleFineFamily_one`,
  `heq_nested_kpTripleFineFamily_two`: a family of letters read on the flattened
  refinement and identified with its three consecutive runs.

The module is internal bookkeeping for the triple products used in the proof of
`KPSegmentSingletonBaseStatement`; it states no result of the literature.
