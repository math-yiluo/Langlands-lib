# Partial Euler products for adjacent block swaps of `GL_N`

Module `Langlands.Global.GeneralLinearAdjacentSwapEulerProduct`.

Mœglin–Waldspurger ("Le spectre résiduel de GL(n)", Ann. Sci. ÉNS 22 (1989), §I.1, p. 607 and
§II.1, pp. 643–644) write a global intertwining operator of `GL_N` as a scalar built from
Rankin–Selberg L-functions of pairs times a product of normalized local operators. For the
operator of an elementary symmetry exchanging adjacent blocks `j`, `j + 1`, the unramified part
of the scalar is the partial ratio `L^S(s_j - s_{j+1}, π_j × π_{j+1}^∨) /
L^S(1 + s_j - s_{j+1}, π_j × π_{j+1}^∨)`. This module proves that factorization for the
adjacent-swap intertwining integral of `GL_N` at points of the standard compact subgroup. The
hypothesis is that the restriction of the section to the merged block is a section of a
cuspidal pair. The module combines two results:

- `intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral` (module
  `Langlands.Global.GeneralLinearAdjacentSwapStandard`): the adjacent-swap integral at `k`
  with parameter `determinantParameter F B s` is the standard block-swap integral
  `blockSwapStandardIntegral F r t` at `1`, on the line `(s_j - s_{j+1}) • lineParameter F r t`,
  of `x ↦ φ(ι(x) k)`.
- `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul` (module
  `Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral`): on a right half-plane,
  the standard block-swap integral of a spherical cuspidal-pair section, at a point integral
  outside `S` with integrable kernel, is `partialBlockSwapScalar` times the integral of the
  twisted kernel over the matrices integral outside `S`.

`partialBlockSwapScalar D D' hD hD' s` (module
`Langlands.Global.GeneralLinearResidualBlockSwapEulerProduct`) is the quotient
`partialEulerProduct D D' hD hD' s / partialEulerProduct D D' hD hD' (s + 1)` of partial pair
Euler products over the finite places outside `S`. In `IsSection T T'` the second block carries
`dualRealization T'`, so `T'` stands for the contragredient of the block `j + 1`.

## Contents

All declarations are in namespace `Langlands.Global.GeneralLinearIntertwiningLevi`. Let
`B : BlockShape N`, `h : j + 1 < B.length`, `hr : B.size j = r + 1`, `ht : B.size (j + 1) = t + 1`,
and `C = B.permute (B.adjacentSwap j h)`.

- `adjacentSwapRestriction F B j h hr ht φ k` (definition): the function on the adelic matrix
  group `GL_{r+t+2}(𝔸)` (`AdelicGL F (r + t + 2)`)
  `y ↦ φ (adjacentMergeBlockEmbedding F C j h (rankTransport F _ (e⁻¹ y)) * k)`, with
  `e = GeneralLinearGroupPoints.adelicHomeomorph F (r + t + 2)` the comparison of the adelic
  points of the group scheme with the adelic matrix group. `adjacentMergeBlockEmbedding`
  (module `Langlands.Global.GeneralLinearAdjacentSwapStages`) embeds `GL_d(𝔸)` as the merged
  block of `C.adjacentMerge j h`, and `rankTransport` (module
  `Langlands.Global.GeneralLinearAdjacentSwapStandard`) transports along
  `r + t + 2 = d` (`adjacentSwap_merged_size_eq`).
- `blockSwapSchemeSection_adjacentSwapRestriction`: `blockSwapSchemeSection F r t` of this
  function is `x ↦ φ (adjacentMergeBlockEmbedding F C j h (rankTransport F _ x) * k)`. Proof:
  `blockSwapSchemeSection` composes with `e`, and `e⁻¹ (e x) = x`.
- `intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul` (main theorem). Assume the
  hypotheses of `intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral` (`iU`, `jV`
  with the block unipotent ranges for `B` and `C`, `U` unipotent, `φ` continuous and left
  invariant under the adelic points of the image of `U`, `k` in the standard compact subgroup).
  Let `ψ = adjacentSwapRestriction F B j h hr ht φ k`. Assume also cuspidal realizations
  `T`, `T'` with spectral presentations `D`, `D'` and a presentation `Dd` of
  `dualRealization T'`, whose exceptional sets lie in `S`, and `IsSection T T' ψ` and
  `IsSphericalSectionOutside T T' S ψ`. Then there is `σ : ℝ` such that for every
  `s : Fin B.length → ℂ` with `σ < Re (s_j - s_{j+1})` for which
  `blockSwapTwistedKernel ψ (s_j - s_{j+1}) 1` is integrable for
  `rectangleMeasure F (t + 1) (r + 1)`,

  ```
  intertwiningIntegral (adjacent swap at j) φ (determinantParameter F B s) k
    = partialBlockSwapScalar D D' hD hD' (s_j - s_{j+1}) *
        ∫ Y in integralOutside F r t S, blockSwapTwistedKernel ψ (s_j - s_{j+1}) 1 Y
          ∂rectangleMeasure F (t + 1) (r + 1).
  ```

  Proof: take `σ` from `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul` for `ψ` and
  apply it at the point `1`. Its integrality condition holds because `Oneplace.comp` and `e`
  are multiplicative, so they send `1` to `1`, which lies in every local integral subgroup.
  Rewrite its left side with `blockSwapSchemeSection_adjacentSwapRestriction`, and the
  adjacent-swap integral with
  `intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral`.

## Scope

The hypotheses `IsSection T T' ψ` and `IsSphericalSectionOutside T T' S ψ` concern the
restriction `ψ` and are not derived here from properties of `φ` as a section induced from the
cuspidal data of all blocks of `B`. The integrability of the twisted kernel is also a
hypothesis. Only points `k` of the standard compact subgroup are treated, and the semilocal
integral is not identified with local intertwining operators.
