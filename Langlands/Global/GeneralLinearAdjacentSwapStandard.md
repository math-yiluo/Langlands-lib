# Adjacent block swaps of `GL_N` as standard block-swap integrals

Module `Langlands.Global.GeneralLinearAdjacentSwapStandard`.

Let `B` be a block shape of `GL_N` and let the adjacent blocks `j`, `j + 1` have sizes `r + 1`
and `t + 1`. Mœglin–Waldspurger ("Le spectre résiduel de GL(n)", Ann. Sci. ÉNS 22 (1989),
§I.1, pp. 607–608) decompose the intertwining operators of `GL_N` into products of operators
attached to elementary symmetries, i.e. adjacent block transpositions, and note that these
operators are invariant under translation of the exponent vector `s ∈ ℂ^m` by the diagonal
subspace. By induction in stages, an adjacent transposition is a two-block operator of the
merged `GL_{r+t+2}`, and modulo the diagonal it depends only on `s_j - s_{j+1}`. The module `Langlands.Global.GeneralLinearAdjacentSwapStagesTwist` proves the
induction-in-stages step: at a point `k` of the standard compact subgroup, the adjacent-swap
intertwining integral equals a two-block intertwining integral on `GL_d`, `d` the size of the
merged block, with the exponents `(s_j, s_{j+1})`. That two-block integral uses the source
two-block shape `adjacentSwapSourceShape B j h` of `GL_d`, not the shape `blockShape r t` of
`GL_{r+t+2}` of the standard block-swap integral `blockSwapStandardIntegral F r t` (module
`Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral`). This module transports
the two-block integral to `blockShape r t` along `r + t + 2 = d`, and then removes the ambient
part of the parameter with `blockSwapStandardIntegral_determinantParameter` (module
`Langlands.Global.GeneralLinearIntertwiningDeterminantShift`). The result is the standard
block-swap integral at `1` on Shahidi's line, `(s_j - s_{j+1}) • lineParameter F r t`, with
`lineParameter F r t = ((t + 1) det₁ - (r + 1) det₂) / (r + t + 2)` (module
`Langlands.Global.Factors.CuspidalPairSchemeSeries`).

## Contents

All declarations are in namespace `Langlands.Global.GeneralLinearIntertwiningLevi`.

### Rank transport

- `rankTransport F h` (definition): for `h : m = n`, the map from the adelic points of the group
  scheme `GL_m` to those of `GL_n` given by transport `x ↦ h ▸ x` along `h`.
- `rankTransport_rfl`: along `rfl` it is the identity (by `rfl`).
- `intertwiningIntegral_twoBlock_shape_congr`: for equal block shapes `R = R'` of `GL_d`, the
  intertwining integrals with the unipotent radical of `R`, resp. `R'`, the two-block unipotent
  target of sizes `(a₂, b₂)` and the block swap point `blockSwapPoint` for `a₁ + b₁ = d` agree,
  the exponent vector `s` being reindexed by `Fin.cast` along the equality of the block counts.
  Proof: `subst` the equality of shapes; the two sides are then the same term.
- `intertwiningIntegral_rankCast_eq_blockSwapStandardIntegral`: for `hd : r + t + 2 = d` and
  sizes `a₁ = r + 1`, `b₁ = t + 1`, `a₂ = t + 1`, `b₂ = r + 1`, the two-block swap intertwining
  integral at `1` on `GL_d` for the shape `(blockShape r t).rankCast hd` with exponents
  `![s₁, s₂]` equals
  `blockSwapStandardIntegral F r t (fun x => f (rankTransport F hd x))
  (determinantParameter F (blockShape r t) ![s₁, s₂]) 1`.
  Proof: `subst` the size equalities and `hd`; both sides are then definitionally equal.

### The adjacent swap

For `B : BlockShape N`, `j` with `h : j + 1 < B.length`, `hr : B.size j = r + 1` and
`ht : B.size (j + 1) = t + 1`:

- `adjacentSwap_merged_size_eq`: `r + t + 2` is the size of the merged block of
  `(B.permute (B.adjacentSwap j h)).adjacentMerge j h`. Proof: the merged size is
  `B.size j + B.size (j + 1)` (`adjacentSwap_source_size_add`).
- `adjacentSwapSourceShape_eq_rankCast`: `adjacentSwapSourceShape B j h` equals
  `(blockShape r t).rankCast (adjacentSwap_merged_size_eq B j h hr ht)`. Proof: both have two
  blocks; compare sizes with `BlockShape.ext_of_size` (module
  `Langlands.Group.GL.AdjacentMergeShape`).
- `permute_adjacentSwap_size_succ`, `permute_adjacentSwap_size_self`: the swapped shape has
  sizes `B.size j` at `j + 1` and `B.size (j + 1)` at `j` (`Equiv.swap_apply_right`,
  `Equiv.swap_apply_left`).
- `intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral` (main theorem): under the
  hypotheses of `intertwiningIntegral_adjacentSwap_eq_twoBlock` (the unipotent radical `U` of
  the parabolic of `B` mapped onto its block unipotent subgroup, a closed `V` with image the
  block unipotent subgroup of the swapped shape, `U` unipotent, `φ` continuous and left
  invariant under the adelic points of the image of `U`), together with `hr`, `ht` and `k` in
  the standard compact subgroup:

  ```
  intertwiningIntegral (adjacent swap at j) φ (determinantParameter F B s) k
    = blockSwapStandardIntegral F r t
        (fun x => φ (adjacentMergeBlockEmbedding F C j h (rankTransport F _ x) * k))
        ((s j - s (j + 1)) • lineParameter F r t) 1,
  ```

  where `C = B.permute (B.adjacentSwap j h)` and `adjacentMergeBlockEmbedding F C j h` embeds
  `GL_d(𝔸)` as the merged block (module `Langlands.Global.GeneralLinearAdjacentSwapStages`).
  Proof: rewrite with `intertwiningIntegral_adjacentSwap_eq_twoBlock`, then with
  `intertwiningIntegral_twoBlock_shape_congr` along `adjacentSwapSourceShape_eq_rankCast`; the
  reindexed exponent vector is again `![s j, s (j + 1)]` (`fin_cases`). Then
  `intertwiningIntegral_rankCast_eq_blockSwapStandardIntegral` gives the standard integral, and
  `blockSwapStandardIntegral_determinantParameter` splits off the factor
  `exp (ambientExponent r t (s j) (s (j + 1)) · characterLog 1 det)`. It equals `1` because
  `characterLog 1 = 0`.

## Scope

The theorem is stated at the points `k` of the standard compact subgroup, as
`intertwiningIntegral_adjacentSwap_eq_twoBlock` is; general points follow from the Iwasawa
decomposition and the equivariance of the intertwining integral, which this module does not
prove. Only the unnormalized integrals appear; no normalization by L-functions is made.
