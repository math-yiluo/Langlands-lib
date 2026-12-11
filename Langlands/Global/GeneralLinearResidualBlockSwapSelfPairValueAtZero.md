# The block-swap integral at zero for a contragredient pair

Module: `Langlands.Global.GeneralLinearResidualBlockSwapSelfPairValueAtZero` (namespace
`Langlands.Global.CuspidalPairEisenstein`).

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*
(`moeglin-waldspurger-1989-residual-spectrum`), §III.1, write the global intertwining operator
`M(s)` of the interchange of two cuspidal blocks as `r(s) N(s)`. Here
`r(s) = Λ(s) / (Λ(s + 1) ε(s))` is built from the completed Rankin–Selberg L-function `Λ` and
epsilon factor `ε` of the pair, and `N(s)` is the normalized operator. When the two blocks are
contragredient to each other, `Λ` has simple poles at `0` and `1`, and the functional equation
`Λ(s) = ε(s) Λ(1 - s)` gives `r(0) = -1`. Hence `M(0) = -N(0)` wherever `N` is holomorphic at
`0`. This module proves this for the block-swap integral of the Library, on the line used by
`Langlands.Global.GeneralLinearResidualBlockSwapStandardCompletedNormalization`.

## Definition

`HasRegularValueAt f z₀ w` means that the normal form `toMeromorphicNFOn f univ` of `f` on `ℂ`
is analytic at `z₀` with value `w`. For a meromorphic `f` this says that `f` has a removable
singularity at `z₀` and extends there by `w`. It does not require `f z₀ = w` for the function
`f` itself.

## Results

- `rankOneNormalizingScalar_congr`: if `Λ` and `Λ₀` are meromorphic with the same germs off
  every point (`MeromorphicEq`) and `E` is meromorphic, then
  `rankOneNormalizingScalar Λ E = rankOneNormalizingScalar Λ₀ E`. The quotients
  `Λ(s) / (Λ(s + 1) E(s))` agree near every point off it, because translation by `1` maps
  punctured neighbourhoods to punctured neighbourhoods, and normal forms of germs that agree
  off a point coincide.
- `blockSwap_hasRegularValueAt_zero_of_selfPair`: let `T`, `T'` be cuspidal realizations of
  `GL_(r+1)` trivial on the split centre with `T` contragredient to `T'`, with spectral
  presentations `D`, `P₂`. Let `e` be a finite factor choice for the pair `(D, P₂)` whose dual
  pair is `(P₂, D)`. Let `bR`, `bC` be place parameters of `T` and `esR`, `esC` of `T'`, and
  assume the completed equation `e.CompletedEquationHolds S` for the pair and the swapped
  pair. Let `Λ` be a meromorphic completed L-function of the pair for `e`, and put
  `E = completedPairEpsilonProduct e S bR esR bC esC aR aC`. Let `M` be meromorphic, and let
  the completed normalization `blockSwapCompletedNormalizedValue M Λ E = M / r` agree near `0`,
  off `0`, with a function analytic at `0`. Then
  `HasRegularValueAt M 0 (-toMeromorphicNFOn (blockSwapCompletedNormalizedValue M Λ E) univ 0)`.
- `standardBlockSwap_hasRegularValueAt_zero_of_selfPair`: the same for
  `standardBlockSwapCompletedNormalizedValue e S dR dC aR aC M Λ`, whose epsilon factor is that
  of the Langlands parameters `dR`, `dC` of the archimedean standard pair blocks. The hypotheses
  on `bR`, `bR'`, `bC`, `bC'`, `esR`, `esC`, `dR`, `dC` are the conclusions of
  `exists_standardBlockSwapArchimedeanData`: place parameters, and `IsBlockParameters` for the
  standard pair blocks.
- `blockSwap_hasRegularValueAt_zero_of_selfPair_of_globalEquation`: for a nontrivial additive
  character `ψ` of the adeles trivial on `F` there is a finite set `S` of finite places
  containing the exceptional sets of `D` and `P₂` such that the conclusion of
  `blockSwap_hasRegularValueAt_zero_of_selfPair` holds without the completed-equation
  hypothesis. It holds for every finite factor choice `e` for `(D, P₂)` with dual pair
  `(P₂, D)`, for the archimedean components `aR`, `aC` of `ψ` and for all place parameters.

## Proofs

The Library's `cuspidalPairPole` gives a completed L-function `Λ₀` of the pair for the factor
choice `FinitePairLChoice.ofFactorChoice e` and the archimedean parameters `bR`, `esR`, `bC`,
`esC`, with the simple pole profile at `0` and `1`. Its condition holds because `T` is
contragredient to `T'`. The Library's
`rankOneNormalizingScalar_at_zero_of_swappedCompletedEquation` then shows that
`rankOneNormalizingScalar Λ₀ E` is analytic at `0` with value `-1`. `Λ` and `Λ₀` have the same
Euler product on a right half-plane, so they have the same germs everywhere
(`FunctionalEquationComparison.eq_on_halfplane_meromorphicEq`), and
`rankOneNormalizingScalar_congr` replaces `Λ₀` by `Λ`. The completed epsilon product is entire
(`analyticAt_and_ne_zero_completedPairEpsilonProduct`). The Library's
`blockSwap_normalForms_at_regularScalar` now shows two things. The normal form of `M / r` is
analytic at `0` with value `G(0)`, for the analytic function `G` of the hypothesis. The normal
form of `M` is analytic at `0` with value `r(0) G(0) = -G(0)`.

For the standard version, `completedPairEpsilonProduct_blockSwap_eq` of
`Langlands.Global.GeneralLinearResidualBlockSwapStandardArchimedeanEpsilon` identifies the
completed epsilon product of the presentation parameters `(dR · 0, (dR · 1)^∨)`,
`(dC · 0, (dC · 1)^∨)` with that of the place parameters `(bR, esR)`, `(bC, esC)`, and the first
theorem applies.

In the first two theorems the completed equation is a hypothesis. The last theorem obtains it
from the Library's `cuspidalPairGlobalFunctionalEquation`, with `T'` as the contragredient of
`T` and `T` as that of `T'`. The first relation comes from the Library's symmetry
`CuspidalOperatorRealization.isContragredientOf_symm`. The equation holds for the finite set
`S` of that theorem and for the archimedean components `aR`, `aC` of the additive character.
The holomorphy of the normalization near `0` is also a hypothesis. For the standard
normalization it is part of the conclusion of
`blockSwapCompletedNormalizedValue_removableSingularities_standard`.
