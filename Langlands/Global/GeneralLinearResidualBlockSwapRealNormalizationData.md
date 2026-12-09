# Real-place normalization data for the block swap of a cuspidal pair

## Source

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: the normalized operator is
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, where `M(σ, π, s)` is taken for the Haar measure
  self-dual for `ψ` and `r(σ, π, s)` is the product, over the inversions `(i, j)` of `σ`,
  of `L(s_i − s_j, π_i × π̃_j) / (L(1 + s_i − s_j, π_i × π̃_j) ε(s_i − s_j, π_i × π̃_j, ψ))`.
  At a real place the factors are those of the Langlands parameters of the blocks. The
  Library's form of this normalization with fixed witnesses is
  `Langlands.NormalizedIntertwining.Archimedean.IsNormalizedPresentationWith` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationWith`).
- A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case* (source
  `knapp-1994-archimedean-llc`), Theorem 1 (c), p. 400: two Langlands quotients are
  equivalent exactly when their data agree up to a permutation. The Library states and
  proves this for `GL_n(ℝ)` as `Langlands.Archimedean.realLanglandsQuotientUnique`
  (statement `RealLanglandsQuotientUniqueStatement`).

This module applies the two to the two-block swap of a pair of cuspidal automorphic
representations `Π` of `GL_(r+1)` and `Π'` of `GL_(t+1)` over a number field, at a real
place `v`. The two blocks are the real standard blocks of the real place parameters of `Π`
and of a contragredient `Π̃'` of `Π'`. The point is that the normalizing factor at `v`,
built from Langlands parameters of these blocks, has the pair `L`-factor of the place
parameters of `(Π_v, Π'_v)` in its denominator. The global Rankin–Selberg `L`-function of
`(Π, Π')` is built from these parameters.

## Langlands parameters of an irreducible real standard block

In namespace `Langlands.NormalizedIntertwining.Archimedean`:

- `isIrreducibleRealStandardGKModule_of_bijective`: if `T` is a bijective
  `(𝔤, K)`-intertwiner from the `O(n)`-finite part of the real standard module of `es` onto
  that of `ds` (`IsRealStandardIntertwiner`), and the module of `ds` is irreducible, then so
  is the module of `es`. It transports irreducibility from the target back to the source; the
  generic `isIrreducibleGKModule_of_bijective` of the same namespace transports it forward.
- `perm_of_isRealLanglandsParameter`: two Langlands parameters (`IsRealLanglandsParameter`)
  of an irreducible admissible block of `GL_n(ℝ)` are permutations of each other. This is
  `realLanglandsQuotientUnique` applied to the `(𝔤, K)`-module of the block.
- `exists_bijective_of_isRealLanglandsParameter`: let `realRank ds = n` and let the real
  standard module of `ds` be irreducible. Then for every Langlands parameter `es` of the
  block `realStandardBlock n ds` there is a bijective `(𝔤, K)`-intertwiner from the standard
  module of `es` onto that of `ds`.
- `realPairLFactor_denominator_of_isRealLanglandsParameter`: under the same hypotheses, for
  every list `xs` of real blocks, `realPairLFactor es xs` and `realPairLFactor ds xs` have the
  same denominator, and so do `realPairLFactor xs es` and `realPairLFactor xs ds`.
- `realPairLFactor_dual_denominator_of_pairing`: let the real standard modules of `es` and
  `dds` (both of rank `n`) be irreducible, with a nonzero invariant pairing `P` between them
  (`IsRealStandardInvariantPairing`). For a Langlands parameter `ps` of the block of `dds`
  and every list `xs`, `realPairLFactor xs (ps.map dualBlock)` and `realPairLFactor xs es`
  have the same denominator.
- `realNormalizingFactorFunctions_eq_of_perm`: the real normalizing numerator and denominator
  (`normalizingNumerator`, `normalizingDenominator` for `realParameterSystem`) are unchanged
  when each block parameter list is replaced by a permutation of it.
- `realNormalizingFactors_eq_of_isBlockParameters`: for irreducible admissible blocks, any
  two families of block parameters (`IsBlockParameters`) give the same normalizing numerator
  and denominator, for every permutation `σ` and every `a`.

## The two-block swap at a real place

In namespace `Langlands.Global.GeneralLinearResidual`:

- `realStandardPairBlocks r t ds dds` is the pair of blocks
  `(realStandardBlock (r + 1) ds, realStandardBlock (t + 1) dds)` of shape
  `CuspidalPairEisenstein.blockShape r t`.
- `realStandardPairBlocks_isIrreducibleAdmissible`: if `ds` and `dds` are real place
  parameters (`HasRealPlaceParameter`) at `v` of cuspidal realizations `T` and `Td`, both
  blocks are irreducible and admissible.
- `exists_realBlockSwapNormalizationData`: let `ds`, `dds`, `es` be real place parameters at
  `v` of the cuspidal realizations `T`, `Td`, `T'`, with `Td` contragredient to `T'`
  (`IsContragredientOf`), and let `a ∈ ℝ^×`. Write `τ` for the transposition of the two
  blocks. Then there are Langlands parameters `ps` of the two blocks, a presentation `P₀`
  of `M(τ, π, ·)` and a presentation `P` of `N(τ, π, ·)` such that
  `IsNormalizedPresentationWith realParameterSystem a τ π ps P₀ P` holds for
  `π = realStandardPairBlocks r t ds dds`. Moreover
  `realPairLFactor (ps 0) ((ps 1).map dualBlock)` and `realPairLFactor ds es` have the same
  denominator.

## Proofs

For `exists_bijective_of_isRealLanglandsParameter`, replace `ds` by
`ds.flatMap realBlockNormalize`. This list has the same standard module and only induced
blocks of positive weight. Then sort it by decreasing real exponent with `List.mergeSort` to
get a list `es₀` in Langlands order. The Library's `realStandardEquiv_of_perm_irreducible`
gives a bijective intertwiner from the module of `es₀` onto the module of the normalized
list. `RealSurjectiveIntertwinerExists.of_eq` gives a surjective intertwiner from there onto
the module of `ds`, and it is injective because its kernel is a `(𝔤, K)`-submodule of an
irreducible module. So `es₀` is a Langlands parameter of the block. By
`perm_of_isRealLanglandsParameter`, `es` is a permutation of `es₀`. A second application of
`realStandardEquiv_of_perm_irreducible` then gives the bijection from the module of `es`.

The two denominator statements apply the Library's `realStandardIntertwinerPairL` to that
bijection. In the dual case they apply `realStandardPairingPairL` to the pairing
`(f, g) ↦ P(g, T f)` between the modules of `ps` and `es`. This pairing is invariant
because `T` is an intertwiner, and nonzero because `T` is onto.

For the main statement, the Library's `exists_realBlockParameters` gives the parameters
`ps`, and `exists_realNormalizedPresentationWith` gives `P₀` and `P`. The first block has
the denominators of `ds` by `realPairLFactor_denominator_of_isRealLanglandsParameter`. For
the second block, `RealPlaceContragredient.exists_realStandardInvariantPairing` gives a
nonzero invariant pairing between the standard modules of `es` and `dds`, and
`realPairLFactor_dual_denominator_of_pairing` gives the denominators of `es`.

## Scope

The module only treats real places. At a complex place the matching argument is the same
with `complexLanglandsQuotientUnique`. There the existence of the unnormalized presentation,
`UnnormalizedPresentationExistenceFor ℂ`, is a hypothesis of
`exists_complexNormalizedPresentationWith`; the Library proves it as the second component of
`unnormalizedPresentationExistence`, so the complex-place version needs no further input of
this kind.
