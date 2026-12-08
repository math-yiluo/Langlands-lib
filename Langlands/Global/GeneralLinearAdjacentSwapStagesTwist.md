# Induction in stages for an adjacent block swap: parameter twists and intertwining integrals

## Statements

### Entries of the single-block embedding

Let `D` be a block shape of `GL_n` (`Langlands.GeneralLinear.BlockShape n`), `m` a block of `D`,
`A` a commutative ring, and `blockShapeSingleEmbedding D A m : GL_{D.size m}(A) →* GL_n(A)` the
homomorphism placing a matrix in block `m` and the identity in the other blocks.

- `blockShapeSingleEmbedding_apply_same`: inside block `m` the image has the entries of the
  matrix, `ι(X) (D.index m α) (D.index m β) = X α β`.
- `blockShapeSingleEmbedding_apply_of_not_mem`: if the row `k` or the column `l` is not a
  coordinate of block `m`, then `ι(X) k l` is the entry `(1 : Matrix) k l` of the identity
  matrix.

### The source two-block shape

Let `B` be a block shape of `GL_N` and `h : j + 1 < B.length`. Let `C = B.permute
(B.adjacentSwap j h)` be the shape with the blocks `j`, `j + 1` exchanged, `D = C.adjacentMerge j
h` the shape with these two blocks merged, `m = C.adjacentMergeIndex j h` the merged block and
`d = D.size m`. Write `a = B.size j` and `b = B.size (j + 1)`.

- `adjacentSwap_source_size_add B j h : a + b = d`.
- `adjacentSwapSourceShape B j h` is the block shape of `GL_d` with two blocks, of sizes `a` and
  `b` in this order.
- `index_eq_merged_index_zero`, `index_eq_merged_index_one`: coordinate `u` of block `j` of `B`
  is the coordinate `D.index m (R.index 0 u)` of `GL_N`, and coordinate `v` of block `j + 1` of
  `B` is `D.index m (R.index 1 v)`, where `R = adjacentSwapSourceShape B j h`. So the blocks `j`
  and `j + 1` of `B` fill the merged block in their original order.
- `index_ne_merged_index`: the coordinates of every other block of `B` lie outside the merged
  block.

### Parabolic and Levi projection

Write `ι = blockShapeSingleEmbedding D A m`. Let `X ∈ GL_d(A)` lie in the parabolic
`R.parabolic A` of block upper triangular matrices for `R`.

- `blockShapeSingleEmbedding_mem_parabolic`: `ι(X)` lies in the block upper triangular parabolic
  `B.parabolic A`.
- `leviProjection_singleEmbedding_of_ne`: for every block `i` of `B` other than `j` and `j + 1`,
  the diagonal block `i` of `ι(X)` is the identity.
- `leviProjection_singleEmbedding_zero`, `leviProjection_singleEmbedding_one`: the diagonal
  blocks `j` and `j + 1` of `ι(X)` for `B` are the first and the second diagonal block of `X`
  for `R`.

### The standard compact subgroup

Let `F` be a number field with adeles `𝔸`, and `standardCompact F n` the standard maximal compact
subgroup of `GL_n(𝔸)` (`PrimitiveAdelicHeight.standardCompact`).

- `blockShapeSingleEmbedding_mem_standardCompact`: for any block shape `D` of `GL_n` and block
  `m`, the single-block embedding carries `standardCompact F (D.size m)` into
  `standardCompact F n`.
- `adjacentMergeBlockEmbedding_mem_standardCompactPoints`: the embedding
  `adjacentMergeBlockEmbedding F C j h` of the adelic points of `GL_d` into those of `GL_N`
  (module `GeneralLinearAdjacentSwapStages`) carries `standardCompactPoints F d` into
  `standardCompactPoints F N`. These are the standard compact subgroups on the group-scheme
  points (`AdelicBlockEisensteinGeometry.standardCompactPoints`).

### Height powers and parameter twists

For a block shape `B` of `GL_N`, `isIwasawaCompact_blockParabolic F B` is the Iwasawa
decomposition `GL_N(𝔸) = P_B(𝔸) K` for the standard parabolic `P_B` of `B` and the standard
compact `K`. For complex exponents `s : Fin B.length → ℂ`, the character parameter
`determinantParameter F B s` (module `Factors.CuspidalPairTwistedSections`) is
`∑_i s_i ⊗ det_i`. Its height power at `g = p k` is `∏_i |det p_i|^{s_i}`, where `p_i` are the
diagonal blocks of `p`. The parameter twist of a function `φ` is
`parameterTwist φ λ g = φ(g) · heightPower λ g`. Write `ι = adjacentMergeBlockEmbedding F C j h`
and `R = adjacentSwapSourceShape B j h`.

- `heightPower_adjacentMergeBlockEmbedding`: for every `y ∈ GL_d(𝔸)`,
  `heightPower_B (determinantParameter F B s) (ι y) =
  heightPower_R (determinantParameter F R ![s_j, s_{j+1}]) y`.
- `parameterTwist_adjacentMergeBlockEmbedding`: for every function `φ` on `GL_N(𝔸)` and every
  `y ∈ GL_d(𝔸)`,
  `parameterTwist_B φ (determinantParameter F B s) (ι y) =
  parameterTwist_R (φ ∘ ι) (determinantParameter F R ![s_j, s_{j+1}]) y`.

So the restriction along the merged block of the `B`-twisted function `φ_λ` is the twist of
`φ ∘ ι` for the two-block parabolic of `GL_{a+b}` with the exponents `(s_j, s_{j+1})`.

### Two-block unipotent subgroups

Write `twoBlockWeight hab` (`Langlands.GeneralLinear.twoBlockWeight`, for `hab : a + b = n`) for
the weight on the coordinates of `GL_n` that is `1` on the first `a` coordinates and `0` on the
last `b`. Its block unipotent subgroup `blockUnipotent (Fin n) A (twoBlockWeight hab)` consists
of the matrices `[[1, X], [0, 1]]` with `X` of size `a × b`.

- `twoBlockWeight_congr`: for `hab : a + b = n` and `hab' : a' + b' = n` with `a = a'`, the two
  weights are equal.
- `blockUnipotent_twoBlockWeight_eq_adjacentSwapSourceShape`: for every commutative ring `A`,
  the upper two-block unipotent subgroup of `GL_d` with block sizes `(a, b)`, written with the
  size identity `adjacentSwap_size_add B j h : C.size (j + 1) + C.size j = d` of the swapped
  shape `C`, equals `blockUnipotent (Fin d) A (blockShapeWeight R)`, the unipotent radical of
  the block parabolic of `R`.
- `range_blockUnipotentInclusion_adjacentSwapSourceShape`: the image of the scheme inclusion
  `AdelicBlockEisensteinGeometry.blockUnipotentInclusion F R` of the unipotent radical of
  `P_R`, composed with the inclusion of `P_R` into `GL_d`, is this two-block unipotent
  subgroup over `F`.

### Induction in stages at points of the standard compact subgroup

`intertwiningIntegral_adjacentSwap_eq_twoBlock`: take the hypotheses of
`intertwiningIntegral_adjacentSwap_eq_blockSwap` (module `GeneralLinearAdjacentSwapStages`):
group schemes `U`, `V` over `F` with `iU : U → P_B` onto the unipotent radical of `P_B`,
`U` unipotent, and a closed immersion `jV : V → GL_N` onto the unipotent radical of the block
parabolic of `C`; a continuous function `φ` on `GL_N(𝔸)` that is left invariant under the
adelic points of the unipotent radical of `P_B`; and exponents `s : Fin B.length → ℂ`. Let `w`
be the permutation point of the block permutation of the adjacent transposition at `j`. Then
for every `k ∈ standardCompactPoints F N`,

```text
M_B(w) φ_λ (k) = M_R(w₂) ψ_{λ'} (1),
```

where:

- the left side is the intertwining integral
  `(isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV w φ λ k` with
  `λ = determinantParameter F B s`;
- `ψ(y) = φ(ι(y) k)` on `GL_d(𝔸)`, and `λ' = determinantParameter F R ![s_j, s_{j+1}]`;
- the right side is the intertwining integral at `1` of `ψ` and `λ'` for
  `isIwasawaCompact_blockParabolic F R`, with `blockUnipotentInclusion F R`, the inclusion
  `blockUnipotentHom` of the upper two-block unipotent subgroup with block sizes `(b, a)`, and
  the two-block swap point `GeneralLinearResidual.blockSwapPoint (adjacentSwap_size_add B j h)`.

So at points of `K`, the intertwining integral of an adjacent block swap of `GL_N` is the
two-block intertwining integral on the merged `GL_{a+b}` of a restricted function, with the
exponents of the two blocks.

## Mathematical origin

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction,
printed p. 606 (PDF p. 3), motivate the study of poles along spectral paths. Section I.1,
p. 608, factors local normalized operators into elementary symmetries. Mœglin and Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), §II.1.6, pp. 87 and 89–90, give the
adelic integral and its reduction in the intermediate Levi. Section I.1.13, p. 18, specifies
the rational covolume-one measure.

For `GL_N`, `GeneralLinearAdjacentSwapStages` reduces the integral to the two-block swap
integral for `y ↦ φ_λ(ι(y) g)`. The determinant computation in
`parameterTwist_adjacentMergeBlockEmbedding` identifies the restricted parameter twist with
the twist on `GL_{a+b}` with the two adjacent exponents. Right `K`-invariance of the height
power gives the same identification for `y ↦ φ(ι(y) g)` when `g ∈ K`, yielding
`intertwiningIntegral_adjacentSwap_eq_twoBlock`. Sources
`moeglin-waldspurger-1989-residual-spectrum` and
`moeglin-waldspurger-1995-spectral-decomposition`.

## Proofs

- `blockShapeSingleEmbedding_apply_same` unfolds the single embedding to the Levi embedding of
  `Pi.mulSingle m X` and uses `leviEmbedding_apply_same`. For
  `blockShapeSingleEmbedding_apply_of_not_mem`, write the row and the column as coordinates of
  blocks `p` and `q`. If `p = q`, then `p ≠ m` by hypothesis, block `p` of `Pi.mulSingle m X` is
  the identity, and the coordinate map of block `p` is injective. If `p ≠ q`, the Levi embedding
  has entry zero there (`leviEmbedding_apply_ne`), and the two coordinates differ.
- The coordinate lemmas compare values. The value of `X.index i x` is the sum of the sizes of the
  blocks before `i` plus `x` (private `offset`). For the merged block, the offset of `m` in `D`
  equals the offset of `j` in `C` (`adjacentMerge_size_of_lt`). This equals the offset of `j` in
  `B`, because the transposition fixes all earlier blocks. Blocks before `j` end before the
  offset of `j`, and blocks after `j + 1` begin after the end of block `j + 1`
  (`index_lt_index_of_block_lt`). This gives `index_ne_merged_index` by `omega`.
- `blockShapeSingleEmbedding_mem_parabolic` uses `BlockShape.mem_parabolic_iff`: entries of
  blocks `(i, i')` with `i' < i` vanish. If both `i` and `i'` are among `j, j + 1`, then
  `i = j + 1` and `i' = j`, and the entry is `X (R.index 1 a) (R.index 0 b) = 0` because `X` is
  in the parabolic of `R`. Otherwise one of the two coordinates lies outside the merged block.
  The entry is then an off-diagonal entry of the identity, because coordinates of different
  blocks differ.
- The three Levi projection lemmas compare entries (`leviProjection_apply` holds by definition).
  They use the coordinate lemmas, `blockShapeSingleEmbedding_apply_same`, and, off the merged
  block, `blockShapeSingleEmbedding_apply_of_not_mem` with the injectivity of the block
  coordinates.
- `blockShapeSingleEmbedding_mem_standardCompact` reduces to the statement that a block diagonal
  matrix whose blocks are standard compact is standard compact. A private lemma proves this as
  in the module `GeneralLinearStandardFamilyCompact`
  (`GeneralLinearStandardFamily.leviEmbedding_mem_standardCompact_iff`), here for number fields
  in any universe. The archimedean component is unitary or orthogonal at each place, because a
  conjugated block diagonal matrix of unitary blocks is unitary. The finite component is
  integral together with its inverse, because the entries of a block diagonal matrix are entries
  of the blocks or zero. Block `m` of `Pi.mulSingle m k` is `k` and the other blocks are `1`.
  `adjacentMergeBlockEmbedding_mem_standardCompactPoints` follows, because both compact
  subgroups are preimages of `standardCompact` under `adelicEquiv`.
- `heightPower_adjacentMergeBlockEmbedding`: write `y = q₂ k₂` with `q₂ ∈ P_R(𝔸)` and
  `k₂ ∈ K_d` (`IsIwasawaCompact.exists_eq`). By `heightPower_determinantParameter`, the right
  side is the Levi character `∏_{i ∈ {0,1}} |det (q₂)_i|^{s'_i}` of the diagonal blocks of `q₂`.
  The point `ι(q₂)` is the image of a point `q` of `P_B(𝔸)` (the parabolic lemma, transported by
  `blockParabolicPointsEquiv`), and `ι(k₂) ∈ K_N`. So `ι(y) = q · ι(k₂)` is an Iwasawa
  factorization for `B`, and the left side is `∏_i |det q_i|^{s_i}`. By the Levi projection
  lemmas, the factors with `i ∉ {j, j + 1}` are `1` (`Finset.prod_eq_mul`). The factors at `j`
  and `j + 1` are the factors of `q₂` at `0` and `1` (`Fin.prod_univ_two`).
- `parameterTwist_adjacentMergeBlockEmbedding` unfolds the parameter twist and applies the
  height power identity.
- `twoBlockWeight_congr`: after substituting `a = a'`, also `b = b'` by `omega`, and the
  weights agree by definition.
- `blockUnipotent_twoBlockWeight_eq_adjacentSwapSourceShape`: by `twoBlockWeight_congr`, the
  weight is `twoBlockWeight (adjacentSwap_source_size_add B j h)` (the side condition is
  `C.size (j + 1) = B.size j`, since the transposition exchanges `j` and `j + 1`). A private
  lemma computes `blockShapeWeight R = twoBlockWeight - 1`: on coordinates of block `0` of `R`
  both sides are `0`, on block `1` both are `-1` (`blockShapeWeight_index`,
  `twoBlockWeight_inl`, `twoBlockWeight_inr`). The two weights differ by a constant, so they
  induce the same order on coordinates, and the two unipotent subgroups contain each other
  (`blockUnipotent_le_of_le`, `omega`).
- `range_blockUnipotentInclusion_adjacentSwapSourceShape` rewrites the composite by
  `blockUnipotentInclusion_comp`, uses that `blockUnipotentHom` represents `blockUnipotent`
  (`isRepresentedBy_blockUnipotent`), and applies the previous lemma.
- `intertwiningIntegral_adjacentSwap_eq_twoBlock`: by
  `intertwiningIntegral_adjacentSwap_eq_blockSwap`, the left side is the integral over
  `b × a` adelic matrices `X` of `φ_λ(ι(w₂⁻¹ u(X)) k)`, where `u(X)` is the upper two-block
  unipotent point with block sizes `(b, a)` and upper right block `X`
  (`GeneralLinearBlockUnipotent.adelicCoordinates`), and the measure is `rectangleMeasure`.
  By `GeneralLinearResidual.intertwiningIntegral_blockSwap_matrix`, with the image lemma
  above for `U` and the representability of `blockUnipotentHom` for `V`, the right side is
  the integral over the same measure of `blockSwapMatrixIntegrand`, the
  `R`-twist of `ψ` at `w₂⁻¹ u(X)`. Pointwise, `φ` is evaluated at the same point on both sides.
  The height power for `B` at `ι(y) k` equals the height power at `ι(y)`, because it is right
  invariant under `K` (`IsIwasawaCompact.heightPower_mul_right`). By
  `heightPower_adjacentMergeBlockEmbedding` this is the height power for `R` at `y`.
