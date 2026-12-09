# The two-block shape \((pd, qd)\) refined into \(p+q\) blocks of size \(d\)

This module sets up the combinatorics of a product of two representations of ranks \(pd\) and
\(qd\) whose Jacquet modules are read along the uniform shape with \(p+q\) blocks of size \(d\).

- `kpPairCoarseShape hp hq hd`: the block shape \((pd, qd)\) of \(\mathrm{GL}_{(p+q)d}\)
  (`BlockShape.ofPair`).
- `kpPairCoarseRefinement`: its refinement into the uniform shapes with \(p\) and with \(q\) blocks of
  size \(d\); `kpPairCoarseRefinement_length_pos`, `kpPairCoarseRefinement_size`.
- `kpPairCoarse_flatten_length`, `kpPairCoarse_flatten_size`, `kpPairCoarse_flatten_eq`: flattening
  gives the uniform shape with \(p+q\) blocks of size \(d\).
- `kpPairCoarse_flattenIndex_zero`, `kpPairCoarse_flattenIndex_one`: the flattened index of block
  \(j\) of the first (second) coarse block is \(j\) (\(p+j\)); `uniform_index_zero_val`: in the
  uniform shape the first coordinate of block \(i\) is \(id\).
- `IsKPUniformBlockShuffle.pair_lt`: a block shuffle for \((pd, qd)\) preserves the order of two
  uniform blocks lying in the same coarse block.
- `kpPairFineFamily`: a family `lam : Fin (p + q) → KPFamilyRep … d` of letters read on the blocks of
  the flattened refinement (transported along the equalities of ranks with `rankCastRep`), with
  `heq_kpPairFineFamily`, `heq_nested_kpPairFineFamily_zero`, `heq_nested_kpPairFineFamily_one` and
  `heq_kpPairFineFamily_uniform` identifying it with the first \(p\) letters, the last \(q\) letters
  and the whole family.

The module is internal bookkeeping for the products used in the proof of
`KPSegmentSingletonBaseStatement`; it states no result of the literature.
