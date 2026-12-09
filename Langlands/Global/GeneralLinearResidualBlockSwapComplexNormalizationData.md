# Complex-place normalization data for the block swap of a cuspidal pair

## Source

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: the normalized operator is
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, where `M(σ, π, s)` is taken for the Haar measure
  self-dual for `ψ` and `r(σ, π, s)` is the product, over the inversions `(i, j)` of `σ`,
  of `L(s_i − s_j, π_i × π̃_j) / (L(1 + s_i − s_j, π_i × π̃_j) ε(s_i − s_j, π_i × π̃_j, ψ))`.
  At a complex place the factors are those of the Langlands parameters of the blocks. The
  Library's form of this normalization with fixed witnesses is
  `Langlands.NormalizedIntertwining.Archimedean.IsNormalizedPresentationWith` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationWith`).
- A. W. Knapp, *Local Langlands Correspondence: The Archimedean Case* (source
  `knapp-1994-archimedean-llc`), (4.1)–(4.3) and Theorem 4 (a), (c), printed p. 405 (PDF
  p. 415): the classification of the irreducible admissible representations of `GL_n(ℂ)` as
  Langlands quotients of standard modules induced from characters of `ℂ^×` in Langlands
  order, and their uniqueness up to permutation of the characters. The module uses only the
  uniqueness implication: two Langlands-ordered character lists whose standard modules both
  have a nonzero `(𝔤, K)`-intertwiner to the same irreducible admissible module are
  permutations of one another.
  The Library proves this implication as `Langlands.Archimedean.complexLanglandsQuotientUnique`;
  its form for the Langlands parameters of an irreducible admissible block is
  `complexLanglandsParameter_perm`.

This module applies the two to the two-block swap of a pair of cuspidal automorphic
representations `Π` of `GL_(r+1)` and `Π'` of `GL_(t+1)` over a number field, at a complex
place `v`. The two blocks are the complex standard blocks of the complex place parameters of
`Π` and of a contragredient `Π̃'` of `Π'`. The point is that the normalizing factor at `v`,
built from Langlands parameters of these blocks, has the pair `L`- and `ε`-factors of the
place parameters of `(Π_v, Π'_v)`. The global Rankin–Selberg `L`-function of `(Π, Π')` is
built from these parameters. It is the complex-place counterpart of the module
`Langlands.Global.GeneralLinearResidualBlockSwapRealNormalizationData`. At a complex place
the Langlands parameters are permutations of the place parameters themselves, so the
comparison is an equality of the factors, not only of their denominators.

## The inverse character

In namespace `Langlands.LocalFactor.Archimedean.ComplexCharacterData`:

- `inv_inverse`: `d.inv.inverse = d`. Here `inv` is the inverse character used for the
  contragredient place parameter (`complexPlaceContragredientParameter`) and `inverse` is
  the dual of the complex parameter system (`complexParameterSystem.dual`); both invert the
  character and negate weight and exponent.

## Langlands parameters of an irreducible complex standard block

In namespace `Langlands.NormalizedIntertwining.Archimedean`:

- `perm_of_isComplexLanglandsParameter`: let `ds` have length `n > 0` and let the complex
  standard block `complexStandardBlock n ds` be irreducible and admissible. Then every
  Langlands parameter `es` of this block (`IsComplexLanglandsParameter`) is a permutation of
  `ds`.
- `complexNormalizingFactors_eq_of_perm`: the complex normalizing numerator and denominator
  (`normalizingNumerator`, `normalizingDenominator` for `complexParameterSystem`) are
  unchanged when each block parameter list is replaced by a permutation of it.
- `complexNormalizingFactors_eq_of_isBlockParameters`: for irreducible admissible blocks of
  `GL_N(ℂ)`, any two families of block parameters (`IsBlockParameters`) give the same
  normalizing numerator and denominator, for every permutation `σ` and every `a`.

## The two-block swap at a complex place

In namespace `Langlands.Global.GeneralLinearResidual`. The two theorems below are stated
for a number field `F` with the instance `CompactSpace (AdeleQuotient F)`, as in the
Library's cuspidal realizations; the Library proves this instance for every number field as
`Langlands.Global.compactSpace_adeleQuotient`.

- `complexStandardPairBlocks r t ds dds hds hdds`, for lists `ds` and `dds` of lengths
  `r + 1` and `t + 1`, is the pair of blocks
  `(complexStandardBlock (r + 1) ds, complexStandardBlock (t + 1) dds)` of shape
  `CuspidalPairEisenstein.blockShape r t`.
- `complexStandardPairBlocks_isIrreducibleAdmissible`: if `ds` and `dds` are complex place
  parameters (`HasComplexPlaceParameter`) at `v` of cuspidal realizations `T` and `Td`, both
  blocks are irreducible and admissible.
- `exists_complexBlockSwapNormalizationData`: let `ds`, `dds`, `es` be complex place
  parameters at `v` of the cuspidal realizations `T`, `Td`, `T'`, with `Td` contragredient
  to `T'` (`IsContragredientOf`), and let `a ∈ ℂ^×`. Write `τ` for the transposition of the
  two blocks and `π = complexStandardPairBlocks r t ds dds`. Then there are Langlands
  parameters `ps` of the two blocks, a presentation `P₀` of `M(τ, π, ·)` and a presentation
  `P` of `N(τ, π, ·)` such that `IsNormalizedPresentationWith complexParameterSystem a τ π
  ps P₀ P` holds. Moreover `ps 0` is a permutation of `ds`, `ps 1` is a permutation of
  `dds`, and, writing `ps₁^∨ = (ps 1).map ComplexCharacterData.inverse`,
  `complexPairLFactor (ps 0) ps₁^∨ = complexPairLFactor ds es` and
  `complexPairEpsilon (ps 0) ps₁^∨ a c hc z = complexPairEpsilon ds es a c hc z` for every
  `c > 0` and every `z ∈ ℂ`.

## Proofs

For `perm_of_isComplexLanglandsParameter`, sort `ds` by decreasing real part of the exponent
with `List.mergeSort` to get a permutation `es₀` in Langlands order. Since the standard
module of `ds` is irreducible, the Library's `complexStandardPermutation` gives a bijective
`(𝔤, K)`-intertwiner from the module of `es₀` onto that of `ds`. It is nonzero because the
irreducible module is nontrivial, so `es₀` is a Langlands parameter of the block.
`complexLanglandsParameter_perm` then shows that `es` is a permutation of `es₀`, hence of
`ds`.

The two normalizing-factor statements rewrite each factor of the products over inversions
with `complexPairLFactor_perm` and `complexPairEpsilon_perm`; for block parameters the
permutations come from `complexLanglandsParameter_perm`.

For the main statement, the Library's `exists_complexBlockParameters` gives the parameters
`ps`, and `exists_complexNormalizedPresentationWith` gives `P₀` and `P`. Its hypothesis
`UnnormalizedPresentationExistenceFor ℂ` is the second component of the Library's
`unnormalizedPresentationExistence`. By `perm_of_isComplexLanglandsParameter`, `ps 0` is a
permutation of `ds` and `ps 1` is a permutation of `dds`. The Library's
`complexPlaceContragredientParameter` shows that `dds` is a permutation of
`es.map ComplexCharacterData.inv`; mapping by `inverse` and using `inv_inverse` gives that
`ps₁^∨` is a permutation of `es`. The two factor identities then follow from
`complexPairLFactor_perm` and `complexPairEpsilon_perm`.
