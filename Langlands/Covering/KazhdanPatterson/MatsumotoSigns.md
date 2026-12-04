# Column signs of signed permutation matrices

The module `Langlands.Covering.KazhdanPatterson.MatsumotoSigns` defines, for a permutation `σ`
of `Fin n`, the sign `colSign σ k = (-1)^{#{a < k : σ k < σ a}}` (as a unit of the field),
the number of inversions of `σ` ending in column `k`. The signed permutation matrix `N_σ` used
in Matsumoto's construction (`Matsumoto.nmat`) has column `k` equal to `colSign σ k · e_{σ k}`.

The main results describe the change of the signs under a simple reflection
`simpleSwap i = (i, i + 1)`:

* `colSign_simpleSwap_mul`: `colSign (s_i σ) k` equals `colSign σ k` multiplied by a factor
  that is `1` except possibly in the columns sent by `σ` to `i` or `i + 1`, where it is `-1` or
  `1` depending on whether `σ⁻¹` inverts the pair;
* `colSign_mul_simpleSwap`: `colSign (σ s_j) k` equals `colSign σ (s_j k)` multiplied by a factor
  that is `1` outside the columns `j`, `j + 1` and in those columns depends on whether `σ`
  inverts the pair;
* `colSign_simpleSwap`: the sign of `s_i` itself is `-1` in column `i + 1` and `1` in every other
  column;
* `colSign_succ_of_adjacent`: if `σ` maps `j, j + 1` to adjacent positions, the sign of column
  `j + 1` is the sign of column `j` multiplied by `-1` if `σ` reverses their order and by `1` if
  it preserves it.

All signs are units of the field and the statements are given as conditional formulas, so they
hold in every characteristic; in characteristic two `-1 = 1` and all signs equal `1`.

Together these are the column-by-column form of the relations `N_{s_i} N_σ = ε N_{s_i σ}` and
`N_σ N_{s_j} = N_{σ s_j} ε`, with a diagonal sign matrix `ε`, between signed permutation
matrices; they are used in `Langlands.Covering.KazhdanPatterson.MatsumotoMatrices`. The content is
elementary combinatorics of inversions: the proofs compare the defining products factor by
factor, and `simpleSwap_lt_iff` records when a simple reflection preserves the order of two
positions.
