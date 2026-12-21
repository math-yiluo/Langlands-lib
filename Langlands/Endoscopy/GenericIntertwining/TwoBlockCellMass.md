# Jacquet cells on boxes of small off-diagonal entries

For a block shape `B` of `GL_N` and a Haar measure `μ` on `F`, this module computes the mass of
the set of points of the Jacquet cell whose off-diagonal entries lie in a measurable set
`S ∋ 0`. It then evaluates a Jacquet family on a section supported on that set.

## Results

- `BlockShape.offDiagonal_mem_iff_radicalCoordinates`: an element of the upper block radical has
  all off-diagonal entries in `S` exactly when all its radical coordinates lie in `S`. The
  entries outside the radical coordinates are `0` and `0 ∈ S`.
- `BlockShape.radicalEntryMeasure_offDiagonal`: for the product of copies of `μ` on the radical
  coordinates, the set of radical elements with off-diagonal entries in `S` has measure
  `μ(S)^d`, with `d` the number of radical coordinates (`radicalEntryDimension`).
- `measurableSet_jacquetCell_offDiagonal` and `jacquetCell_measure_offDiagonal`: the
  corresponding set of points of `jacquetCell F B μ` is measurable, and its cell measure is
  `μ(S)^d` with `d = B.reverse.radicalEntryDimension`. The auxiliary `reverseRadical_map_one`
  (conjugation by `1` maps the unipotent radical of the reversed shape onto itself) matches the
  definition of the cell measure with the entry measure of the reversed shape.
- `mem_maximalCompact_of_offDiagonal`: a point of the cell whose off-diagonal entries lie in a
  subset `S ∋ 0` of the integers lies in the maximal compact subgroup.
- `entrywiseCharacter_of_offDiagonal`: the Whittaker character `entrywiseCharacter ψ N` is
  trivial on the points of the cell whose off-diagonal entries lie in a set on which `ψ` is
  trivial.
- `JacquetFamily.eval_test_offDiagonal`: let `S ∋ 0` be a measurable set of finite `μ`-measure
  contained in the integers, on which `ψ` is trivial. If a section `f₀` of the
  induced model at `s` takes the value `w` at `long⁻¹ n` when the off-diagonal entries of the
  cell point `n` lie in `S`, and `0` otherwise, then the Jacquet family satisfies
  `Ω_s(f₀) = μ(S)^d · ω(w)` with `d = B.reverse.radicalEntryDimension`.

## Proof of the evaluation

`eval_test_offDiagonal` applies `JacquetFamily.eval_test` (module `TwoBlockJacquetTest`) with
`N₀` the set of cell points with off-diagonal entries in `S`. The hypotheses on `N₀` come from
the membership, character and measure results above.
