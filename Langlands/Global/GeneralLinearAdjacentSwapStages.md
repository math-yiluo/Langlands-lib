# The adjacent block swap of `GL_N` as a two-block swap in one block

## Statements

Let `D` be a block shape of `GL_n` (`Langlands.GeneralLinear.BlockShape n`), with block `i` of
size `D.size i` and coordinate `D.index i x`.

- `singleBlockPerm D i σ`, for a permutation `σ` of `Fin (D.size i)`, is the permutation of
  `Fin n` that sends `D.index i x` to `D.index i (σ x)` and fixes every coordinate of the other
  blocks (`singleBlockPerm_index_same`, `singleBlockPerm_index_of_ne`).

- `permGL_singleBlockPerm`: over any commutative ring `A`, the permutation matrix of
  `singleBlockPerm D i σ` is the image of the permutation matrix of `σ` under
  `blockShapeSingleEmbedding D A i`, which places a matrix of `GL_{D.size i}(A)` in block `i` and
  the identity in the other blocks. The permutation matrices are `permGL`, with
  `(permGL A w) a b = 1` if `a = w b` and `0` otherwise.

Now let `B` be a block shape of `GL_N` with `h : j + 1 < B.length`. Let `s = B.adjacentSwap j h` be
the transposition of the blocks `j` and `j + 1`, and `C = B.permute s`. So the blocks `j`, `j + 1`
of `C` have sizes `b = B.size (j + 1)` and `a = B.size j`. Let `D = C.adjacentMerge j h`, with
merged block `m = C.adjacentMergeIndex j h` of size `d`.

- `adjacentSwap_size_add B j h : a + b = d`, where `a` and `b` are written as
  `C.size (j + 1)` and `C.size j`. With it, `blockSwap (adjacentSwap_size_add B j h)` is the
  permutation of `Fin d` of `Langlands.Automorphic.blockSwap`. Its inverse sends a position
  `z < a` to `z + b` and a position `z ≥ a` to `z - a`, that is, the blocks of sizes `(a, b)` to
  the blocks of sizes `(b, a)`.

- `blockPermutation_adjacentSwap`: the coordinate permutation `B.blockPermutation s`, which
  moves block `s i` of `B` onto block `i` of `C`, equals
  `singleBlockPerm D m (blockSwap (adjacentSwap_size_add B j h))⁻¹`.

Let `F` be a number field and `𝔸` its adeles. `GeneralLinearGroupPoints.adelicEquiv F n`
identifies the adelic points of the group scheme `GL_n` with `GL_n(𝔸)`.

- `adelicEquiv_innerAdelicPoint_permPoint`: the adelic point of the rational permutation point
  `permPoint w` of `GL_d` is the matrix `permGL 𝔸 w`.

- `adjacentMergeBlockEmbedding F C j h` is the group homomorphism from the adelic points of
  `GL_d` to those of `GL_N` that places a matrix of `GL_d(𝔸)` in the merged block `m` of
  `C.adjacentMerge j h` and the identity in the other blocks. It is defined for any block shape
  `C` with `h : j + 1 < C.length`.

- `adjacentMergeLeviPoint_eq_blockEmbedding`: the point `adjacentMergeLeviPoint C j h X` of
  `GeneralLinearAdjacentMergeLeviCoordinates` is the image under
  `adjacentMergeBlockEmbedding F C j h` of the point of the two-block radical of `GL_d` with
  coordinates `X ∈ M_{C.size j × C.size (j+1)}(𝔸)`, that is, of
  `u(X) = [[1, X], [0, 1]]` (`GeneralLinearBlockUnipotent.adelicCoordinates`).

- `innerAdelicPoint_permPoint_adjacentSwap`: the adelic point of `permPoint (B.blockPermutation s)`
  is the image under `adjacentMergeBlockEmbedding F C j h` of the adelic point of the two-block
  swap point `GeneralLinearResidual.blockSwapPoint (adjacentSwap_size_add B j h)` of `GL_d`
  (the permutation point of `(blockSwap _)⁻¹`).

- `intertwiningIntegral_adjacentSwap_eq_blockSwap`: take the hypotheses of
  `intertwiningIntegral_adjacentSwap_eq_rectangle`. These are the standard parabolic
  `blockParabolicScheme (blockShapeWeight B)` with the Iwasawa compact
  `AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B`, the source radical of `B`
  and the target radical of `C`, a continuous `φ` invariant under the source radical, a
  parameter `λ` and `g ∈ GL_N(𝔸)`. Write `ι = adjacentMergeBlockEmbedding F C j h`,
  `w₂` for the adelic point of `blockSwapPoint (adjacentSwap_size_add B j h)` and `φ_λ` for
  `parameterTwist φ λ`. Then

  `intertwiningIntegral iU jV (permPoint (B.blockPermutation s)) φ λ g = ∫_{X ∈ M_{b×a}(𝔸)} φ_λ(ι(w₂⁻¹ · u(X)) · g) d(rectangleMeasure F b a)(X)`.

  Here `u(X)` is the point with coordinates `X` of the two-block radical of `GL_d` for the sizes
  `b + a = d` (`adjacentMerge_size_eq C j h`). The right side is the integral of
  `blockSwapMatrixIntegrand` of `GeneralLinearResidualBlockSwapMatrixIntegral` (source sizes
  `(a, b)`, target sizes `(b, a)`), with the function `y ↦ φ_λ(ι(y) g)` of `y ∈ GL_d(𝔸)` in place
  of the parameter-twisted section and the identity in place of `g`. This module does not
  identify `y ↦ φ_λ(ι(y) g)` with a parameter-twisted section of a two-block parabolic of
  `GL_d`.

## Proof

`singleBlockPerm D i σ` is `D.indexEquiv⁻¹`, then `Equiv.sigmaCongrRight` of the family
`Pi.mulSingle i σ` of block permutations, then `D.indexEquiv`. Its values on coordinates follow
by unfolding. For `permGL_singleBlockPerm`, write both matrix indices as coordinates
`D.index p x` and `D.index q y`. If `p ≠ q`, both entries are zero. The right side vanishes by
`leviEmbedding_apply_ne`, and the left side because `D.index p x` is not a coordinate of block
`q`. If `p = q`, `leviEmbedding_apply_same` reduces the right side to the entry of
`Pi.mulSingle i (permGL A σ)` at block `p`. This is `permGL A σ` when `p = i` and the identity
otherwise, matching the left side by injectivity of `D.index p`.

`blockPermutation_adjacentSwap` is proved by comparing values in `Fin N`. The value of a
coordinate `X.index i x` is `offset X i + x`, where `offset X i` is the total size of the blocks
before `i` (`finSigmaFinEquiv_apply`). Three offset facts are used.

- The offset of block `j + 1` is the offset of block `j` plus its size (`Fin.sum_univ_castSucc`).
- For a block `c ≠ j + 1` the offsets in `C` and in `B` agree. If `c ≤ j` the summands agree
  termwise. If `c > j + 1` the summands of `C` are those of `B` permuted by the transposition of
  `j` and `j + 1` inside `Fin c` (`Function.Injective.map_swap`, `Equiv.sum_comp`).
- The offset of the merged block `m` of `D` is the offset `o` of block `j` of `C`
  (`adjacentMerge_size_of_lt`).

Strict monotonicity of coordinates across blocks (`index_lt_index_of_block_lt`) bounds the
values: coordinates of `D` in blocks before `m` lie below `o`, those after `m` lie at or above
`o + a + b`, and similarly for the blocks of `B` before `j` and after `j + 1`. For a coordinate
`k`, write `B.blockPermutation s k = C.index i x`, so `k = B.index (s i) x`
(`blockPermutation_symm_index`), and write `k = D.index i' z`. Then case analysis on `i` and on
whether `i' = m`, using the formula for the inverse two-block swap (`blockSwap_inv_apply`),
reduces each case to linear arithmetic (`omega`).

`adelicEquiv_innerAdelicPoint_permPoint` is the computation of the Library's
`adelicHomeomorph_innerAdelicPoint_permPoint` (`affinePointsEquiv_eq_map_pointsEquiv`,
`pointsEquiv_constantPoint_permPoint`, `map_permGL`).
`adjacentMergeLeviPoint_eq_blockEmbedding` holds because `adelicEquiv` sends the point with
coordinates `X` to `blockUnipotent X`. For `innerAdelicPoint_permPoint_adjacentSwap`, apply the
injective map `adelicEquiv F N` to both sides. Then use `adelicEquiv_innerAdelicPoint_permPoint`,
`blockPermutation_adjacentSwap` and `permGL_singleBlockPerm`.

The integral identity rewrites the intertwining integral by
`intertwiningIntegral_adjacentSwap_eq_rectangle` and, under the integral, rewrites the Weyl point
and `adjacentMergeLeviPoint` by the two previous identities. Then `ι` is multiplicative
(`map_mul`, `map_inv`).

## Origin

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction,
printed p. 606 (PDF p. 3), motivate the study of poles along spectral paths. Section I.1,
p. 608, factors local normalized operators into elementary symmetries. Section III.2, p. 655,
uses adjacent-symmetry cancellation in the global argument. Mœglin and Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), §II.1.6, pp. 87 and 89–90, give the
adelic integral and its reduction in the intermediate Levi. Section I.1.13, p. 18, specifies
the rational covolume-one measure. The matrix calculation for `GL_N` identifies the Weyl
element of the adjacent transposition with the embedded two-block swap, giving the two-block
integral of `GL_{a+b}` for `y ↦ φ_λ(ι(y) g)`. Sources
`moeglin-waldspurger-1989-residual-spectrum` and
`moeglin-waldspurger-1995-spectral-decomposition`.
