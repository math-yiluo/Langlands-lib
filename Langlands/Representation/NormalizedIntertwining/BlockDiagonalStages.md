# Block-diagonal permutations and induction in stages

Let `B` be a block shape of `GL_N`, `S : BlockRefinement B` a block shape `S g` of each block
`g` of `B`, and `B.flatten S` the flattened list: the inner blocks of `S 0`, then those of
`S 1`, and so on, numbered by `e = B.flattenBlockEquiv S` (lexicographic order on pairs
`(g, j)`).

## Combinatorics

- `blockDiagonalPermutation B S σ`, for permutations `σ g` of the blocks of `S g`, is
  `e.symm.trans ((Equiv.sigmaCongrRight σ).trans e)`: it sends the inner block `j` of `g` to
  the inner block `σ g j` of `g` (`blockDiagonalPermutation_apply`, `_symm_apply`).
- `blockDiagonalRefinement B S σ` is the refinement `g ↦ permutedShape (S g) (σ g)`.
- `permutedShape_flatten_blockDiagonal`: permuting `B.flatten S` by the block-diagonal
  permutation gives the flattened list of the permuted inner shapes. Both shapes have the same
  length, and the sizes agree at `e q` by `flatten_size_flattenBlockEquiv`.

## Induction in stages at complex inner parameters

For blocks `δ g` of the inner shapes and inner parameters `u g : Fin (S g).length → ℂ`:

- `flatParameter B S u` is the flattened parameter, `u g j` at `e ⟨g, j⟩`.
- `innerBlocks T B S δ u` are the inner inductions `I(δ g, u g)`, viewed as blocks of `B`.
- `blockStagesEquiv` is the Library's `Parabolic.flattenProductInduction` for the twisted
  inner blocks `δ g [u g]`: the normalized outer induction of the inner inductions is the
  normalized induction of the flattened blocks at the flattened parameter.
- `coarseStagesEquiv T B S δ u : I(innerBlocks u, 0) ≅ I(flattened δ, flatParameter u)`
  composes it with `zeroTwistEquiv`, the identity of a block twisted by `|det|^0` with the
  block (`twistedBlocks_zero_representation'`).

Evaluation formulas:

- `coarseStagesEquiv_eval`: the value of `coarseStagesEquiv F'` at `x` is obtained from the
  value of `F'` at `x` by evaluating every inner function at `1` and regrouping the tensor
  (`Parabolic.flattenInnerEvaluation`), a map that does not depend on `x` or `u`.
- `stagesTensorEvaluation T B S δ u m` evaluates the inner functions at the blocks of a Levi
  point `m` and regroups (`Parabolic.flattenCoefficientTensor`);
  `flattenInnerEvaluation_eq` identifies it with the Library's `flattenInnerEvaluation`.
- `inducedEval_levi_mul_of_norm_one`: for a Levi point whose blocks have determinant norm `1`,
  the half modulus is `1`, so left translation by it acts on values by the inducing
  representation (`inducedEval_levi_mul`).
- `coarseStages_eval_levi`: for such a Levi point `b`, the value of `coarseStagesEquiv F'` at
  `b x` is `stagesTensorEvaluation u b` applied to the value of `F'` at `x`. The proof combines
  the two previous formulas: on pure tensors the outer Levi action is the product of the inner
  right translations, and evaluating an inner function at `1` after translating by `b g` is
  evaluating it at `b g`.

These are the evaluation identities behind the intertwining integral in stages
(`BlockDiagonalIntegral`) and the compact charts of the family in stages
(`BlockDiagonalCharts`).
