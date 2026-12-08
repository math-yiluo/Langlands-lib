# Levi reduction of an adjacent block swap

## Statements

Let `B` be a block shape of `GL_N` (`Langlands.GeneralLinear.BlockShape N`): consecutive blocks
of coordinates, block `i` of size `B.size i`, with coordinate `B.index i a` for `a < B.size i`.
Its weight `blockShapeWeight B` gives every coordinate of block `i` the value `-i`, so
`blockUnipotent (blockShapeWeight B)` is the block upper unipotent radical of the standard
parabolic of `B`. For a permutation `e` of the blocks, `B.permute e` is the shape whose block `i`
is the old block `e i`. The coordinate permutation `B.blockPermutation e` sends the coordinate
`a` of block `e i` of `B` to the coordinate `a` of block `i` of `B.permute e`. The Library's
`B.adjacentSwap j h` is the transposition of the blocks `j` and `j + 1` (for
`h : j + 1 < B.length`), and `B.adjacentMerge j h` is the shape in which these two blocks are
merged (`Langlands/Group/GL/AdjacentMergeShape`).

Throughout, `s = B.adjacentSwap j h` and `C = B.permute s`.

- `adjacentSwap_val_permute` evaluates `s` on a block index of `C`: it exchanges `j` and `j + 1`
  and fixes every other index.

- `blockShapeWeight_adjacentMerge_index`: the weight of `B.adjacentMerge j h` at the coordinate
  `B.index i a` is `-i + [j < i]`, that is `-i` for `i ≤ j` and `-(i - 1)` for `i > j`.

- `blockShapeWeight_blockPermutation_symm`: the weight of `B` at the source coordinate of the
  target coordinate `(B.permute e).index i a` is `-(e i)`.

- `leviReductionWeights_adjacentSwap B j h`:

  `LeviReductionWeights (blockShapeWeight C) (blockShapeWeight (C.adjacentMerge j h))
  (blockShapeWeight B) (B.blockPermutation s)`.

  So the merged weight is coarser than the block weight of `C`. Inside the radical of `C`, the
  conjugate of the radical of `B` by the coordinate permutation is exactly the radical of the
  merged shape (`LeviReductionWeights` of `GeneralLinearIntertwiningLeviReduction`).

- `adjacentSwapLevi B R j h` is the subgroup functor
  `leviUnipotent (blockShapeWeight C) (blockShapeWeight (C.adjacentMerge j h))` of `GL_N` over
  `R`. Its points are the matrices of the radical of `C` that lie in the Levi subgroup of the
  merged shape. These are the unipotent matrices that differ from the identity only in the rows of
  block `j` and the columns of block `j + 1` of `C`. That rectangle has size
  `B.size (j + 1) × B.size j`.

- `intertwiningIntegral_adjacentSwap_eq_integral_levi`: let `P` be the standard parabolic
  `blockParabolicScheme (blockShapeWeight B)` with its Iwasawa compact
  `AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B`. Let the unipotent source
  radical `iU : U → P` have range `blockUnipotent (blockShapeWeight B)`, let the target radical
  `jV : V → GL_N` have range `blockUnipotent (blockShapeWeight C)`, and let
  `w = permPoint (B.blockPermutation s)`. For every continuous `φ` left invariant under `U(𝔸)`,

  `hK.intertwiningIntegral iU jV w φ λ g = ∫_{x ∈ L(𝔸)} φ_λ(w⁻¹ x g) dx`,

  where `L = adjacentSwapLevi B F j h` and `dx` is `normalizedHaarMeasure`, the Haar measure
  giving `L(F) \ L(𝔸)` mass one.

  Both sides use the totalized Bochner integral, which is zero for a nonintegrable
  integrand. The equality represents the classical intertwining integral where the kernel
  is absolutely integrable.

## Proof

Write a coordinate of `C` as `C.index i a` (`exists_eq_index`). Its block weight is `-i`
(`blockShapeWeight_index`). Its merged weight is `-i + [j < i]`, from
`blockIndex_adjacentMerge_index` and `adjacentCollapse_val`. Its source weight is `-(s i)`
(`blockShapeWeight_blockPermutation_symm`, from `blockPermutation_index`). Coarseness holds
because `i ↦ -i + [j < i]` is monotone decreasing. For the second condition take positions with
target blocks `i < i'`. Then `-(s i) ≤ -(s i')` (an inversion of `s`) and
`-i + [j < i] ≤ -i' + [j < i']` (equal merged weights) both hold exactly when
`(i, i') = (j, j + 1)`. After `adjacentSwap_val_permute` evaluates `s`, each case closes with
`omega`. The integral statement is `intertwiningIntegral_eq_integral_levi` applied to these
weights.

## Origin

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), introduction,
printed p. 606 (PDF p. 3), motivate the study of poles of intertwining operators along spectral
paths. Section I.1, p. 608, factors local normalized operators into elementary symmetries.
Section III.2, p. 655, uses cancellation for an adjacent symmetry in the global argument.
Mœglin and Waldspurger, *Spectral decomposition and Eisenstein series* (1995), §II.1.6,
pp. 87 and 89–90, give the adelic integral and its reduction in the intermediate Levi.
Section I.1.13, p. 18, specifies the rational covolume-one measure. The block-weight computation
here identifies the integration subgroup for `GL_N` with the two-block radical inside the
merged Levi factor `GL(a + b)`. Sources
`moeglin-waldspurger-1989-residual-spectrum` and
`moeglin-waldspurger-1995-spectral-decomposition`.
