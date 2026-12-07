# Weyl conjugation of block Levi words

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWordReorder`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `B` a block shape of `N` with blocks of sizes
`n_1, …, n_r`, and `σ` a permutation of the blocks. Write `w = weylRepresentative F B σ` and
`σB = permutedShape B σ`, whose block `i` is the block `σ⁻¹ i` of `B`. For a family of words
`D_i` in `𝔤𝔩_{n_i}(F)`, the word `leviWord B D` of the module `InducedDistributionQuotient` lists
the letters of `D_1`, then those of `D_2`, and so on, each embedded in `𝔤𝔩_N(F)` as a block matrix
(`blockLieEmbedding B i`). `R(X_1 ⋯ X_k)` is the iterated right derivative
`iteratedRightDerivative F [X_1, …, X_k]`, with `R(X)f(g) = d/dt f(g exp(tX))|_{t=0}`.

The module shows that conjugating every letter of `leviWord B D` by `w` gives, as a differential
operator on smooth functions, the word `leviWord σB (D ∘ σ⁻¹)`. Conjugation by `w` moves the block
`σ⁻¹ i` of `B` to the block `i` of `σB`. The conjugated word lists the blocks in the order of
`B`, not of `σB`. Letters of different blocks commute, so the blocks can be reordered without
changing the derivative. This is the Lie algebra form of the identity
`w · emb_B(m) · w⁻¹ = emb_{σB}(m ∘ σ⁻¹)` (`weylRepresentative_conj_leviEmbedding`, module
`LeviConjugationMeasure`).

## Main statements

Block-diagonal matrices:

- `blockLieMatrix B Z`: the block-diagonal matrix with diagonal blocks `Z i`, in the standard
  coordinates of `F^N` (`Matrix.blockDiagonal'` reindexed by `B.indexEquiv`).
  `blockLieEmbedding_eq_blockLieMatrix` states that `blockLieEmbedding B i Y` is the
  block-diagonal matrix with the single nonzero block `Y` in position `i`.
- `blockLieMatrix_mul`, `blockLieMatrix_zero`: block-diagonal matrices multiply blockwise, and
  the zero family gives `0`.
- `blockLieEmbedding_mul_of_ne B hab Y₁ Y₂`: for blocks `a ≠ b`,
  `blockLieEmbedding B a Y₁ * blockLieEmbedding B b Y₂ = 0`.
- `expCurve_blockLieMatrix B Z t`: `exp(t · blockLieMatrix B Z)` is the Levi element
  `B.leviEmbedding F (i ↦ exp(t Z_i))`.
- `hasDerivAt_coe_expCurve A`: `t ↦ exp(tA)` has derivative `A` at `0`.
  `eq_of_expCurve_eq`: two matrices with the same exponential curve are equal.

Weyl conjugation:

- `weylRepresentative_conj_blockLieMatrix B σ Z`:
  `w · blockLieMatrix B Z · w⁻¹ = blockLieMatrix σB (i ↦ Z (σ⁻¹ i))`.
- `weylRepresentative_conj_blockLieEmbedding B σ i Y`:
  `w · blockLieEmbedding B (σ⁻¹ i) Y · w⁻¹ = blockLieEmbedding σB i Y`.

Commuting letters, for a smooth function `f` on `GL_N(F)`:

- `rightDerivative_zero_direction f`: `R(0) f = 0`.
- `rightDerivative_comm hf hXY`: if `XY = YX` then `R(X) R(Y) f = R(Y) R(X) f`.
- `iteratedRightDerivative_cons_comm Ys h hf`: if `X` commutes with every letter of `Ys`, then
  `R(X :: Ys) f = R(Ys ++ [X]) f`.
- `iteratedRightDerivative_append_comm Xs Ys h hf`: if every letter of `Xs` commutes with every
  letter of `Ys`, then `R(Xs ++ Ys) f = R(Ys ++ Xs) f`.
- `iteratedRightDerivative_flatMap_perm W hW hp hnd hf`: let `W a` be words indexed by `a ∈ ι`
  such that letters of `W a` and `W b` commute whenever `a ≠ b`. If `l₂` is a permutation of a
  duplicate-free list `l₁`, then `R(W(l₁)) f = R(W(l₂)) f`, where `W(l)` is the concatenation of
  the words `W a` for `a` in `l`, in order.

The main statement:

- `iteratedRightDerivative_map_leviWord B σ D hf`: for a smooth `f`,
  `R(w · leviWord B D · w⁻¹) f = R(leviWord σB (i ↦ D (σ⁻¹ i))) f`, where the left side
  conjugates every letter by `w`.

## Proofs

`blockLieMatrix_mul` is `Matrix.blockDiagonal'_mul` read through the reindexing.
`blockLieEmbedding_mul_of_ne` follows: blockwise, one of the two factors of each block is zero.

`expCurve_blockLieMatrix`: reindexing is an algebra isomorphism, so it commutes with the
exponential (`NormedSpace.map_exp`). The exponential of a block-diagonal matrix is block diagonal
(`Matrix.exp_blockDiagonal'`). The derivative statement `hasDerivAt_coe_expCurve` is the case
`g = 1` of the derivative of `t ↦ g exp(tA)` (`hasDerivAt_mul_expCurve`, module `LeviCurve`). Two matrices with the
same exponential curve have the same derivative at `0`, which gives `eq_of_expCurve_eq`.

`weylRepresentative_conj_blockLieMatrix`: by `eq_of_expCurve_eq` it suffices to compare
exponential curves. The curve of `w Z_B w⁻¹` is `w exp(t Z_B) w⁻¹` (`conj_expCurve`, module
`ExchangeIdentity`), and `exp(t Z_B)` is a Levi element by `expCurve_blockLieMatrix`.
Conjugating a Levi element by `w` permutes its blocks (`weylRepresentative_conj_leviEmbedding`),
and the result is again the exponential curve of a block-diagonal matrix. For a single block,
`weylRepresentative_conj_blockLieEmbedding` follows because `Pi.single (σ⁻¹ i) Y ∘ σ⁻¹` is
`Pi.single i Y`.

The commutation lemmas use the commutator identity `R(X)R(Y) − R(Y)R(X) = R([X, Y])` on smooth
functions (`rightDerivative_commutator`, module `PrincipalSeriesGKModule`). Here `[X, Y] = 0`, and
`R(0) = 0`. `iteratedRightDerivative_cons_comm` moves `X` to the end by induction on `Ys`. It
uses that iterated derivatives of smooth functions are smooth
(`contMDiff_iteratedRightDerivative`). `iteratedRightDerivative_append_comm` moves the letters of
`Xs` one by one. `iteratedRightDerivative_flatMap_perm` is an induction on the permutation
`l₁ ~ l₂`. In the swap case `x :: y :: l ~ y :: x :: l`, the two adjacent words `W y` and `W x`
are exchanged by `iteratedRightDerivative_append_comm`. Their indices are distinct because the
list is duplicate-free.

`iteratedRightDerivative_map_leviWord`: the conjugated word is the concatenation, over the blocks
`a` of `B` in their order, of the words `W a = w · emb_B(a, D_a) · w⁻¹`. Letters of different
blocks commute, since their embeddings multiply to zero in both orders and conjugation preserves
products. The list `[1, …, r]` is a permutation of `[σ⁻¹ 1, …, σ⁻¹ r]`
(`Equiv.Perm.map_finRange_perm`), so `iteratedRightDerivative_flatMap_perm` reorders the blocks.
The reordered word is the concatenation over `i` of `W (σ⁻¹ i)`. Each letter of it is
`blockLieEmbedding σB i Y` by `weylRepresentative_conj_blockLieEmbedding`, which is the word
`leviWord σB (D ∘ σ⁻¹)`.
