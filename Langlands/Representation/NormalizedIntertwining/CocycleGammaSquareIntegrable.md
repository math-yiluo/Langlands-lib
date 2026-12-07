# Reduction of the two-block gamma composition to square-integrable blocks

`GammaCompositionFor` (module `CocycleGammaComposition`) says the following for
an adjacent pair of blocks. The two opposite unnormalized intertwining
operators are taken with the signed lifts and the product of the self-dual
Haar measure. Multiplied by the two certified pair gamma factors, their
composition is the identity on a nonempty open set of parameters.
`TwoBlockGammaCompositionStatement` asserts this for the standard ordered pair
`GL_m × GL_n` of irreducible admissible blocks.

This module states two propositions.

- `SquareIntegrableTwoBlockGammaCompositionStatement` is the same assertion
  when both blocks are, in addition, essentially square-integrable
  (`IsEssentiallySquareIntegrable`: a real power of `|det|` times a
  representation square-integrable modulo the center).
- `TwoBlockGammaCompositionReductionStatement` says that this special case
  implies the general one.

## Source

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel
measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111
(`shahidi-1984-fourier`), Corollary 6.1.4, printed p. 110. Let `π₁` and `π₂`
be irreducible admissible representations of `GL_m` and `GL_n` with
`π₁ ⊂ Ind σ` and `π₂ ⊂ Ind τ`, where `σ = (σ_1, …, σ_r)` and
`τ = (τ_1, …, τ_t)` are irreducible supercuspidal representations of Levi
subgroups (respectively: `π₁`, `π₂` unitary and `σ`, `τ` quasi-tempered).
Then the Plancherel constant satisfies
`μ(s, π₁ ⊗ π₂) = ∏_(i,j) μ(s, σ_i ⊗ τ_j)`. Section 6 (printed p. 106) defines
`μ` by `A(s, π₁ ⊗ π₂, w₀) A(-s, π₂ ⊗ π₁, w₀⁻¹) = μ(s, π₁ ⊗ π₂)⁻¹`, the
composition of the two opposite intertwining operators attached to inverse
Weyl representatives; it depends on the measures defining the operators.

## Relation to the source

The statement follows the pattern of that corollary, reducing an identity for
a pair of blocks to pairs of smaller blocks, with three changes.

- The identity is the composition identity of `GammaCompositionFor`, not a
  formula for `μ`. It concerns supplied presentations `M₁`, `M₂` of the two
  opposite unnormalized operators that satisfy
  `IsSelfDualUnnormalizedPresentation` (signed lifts and the product of the
  self-dual Haar measure), and supplied certified gamma factors `G₁` of the
  pair `(π_i, π̃_j)` and `G₂` of `(π_j, π̃_i)` (`IsBlockPairGammaFactor`). It
  asserts a nonempty open set `U` of parameters such that, at every `s ∈ U`
  where `M₁` is regular at `s` and `M₂` at the permuted parameter, the product
  of the two gamma values times the composition is the identity. The
  composition is then the inverse of the gamma product, so for these
  normalizations the gamma product plays the role of the source's `μ`.
- The blocks are presented as Langlands quotients of standard modules induced
  from essentially square-integrable blocks, not as subrepresentations of
  inductions from supercuspidal blocks. The Library defines the pair factors
  of irreducible representations through the Langlands classification, so
  this is the presentation its gamma certificates provide.
- The intermediate proposition is the same composition identity for
  essentially square-integrable blocks, not a product formula. The products
  over block pairs appear only in the expected proof.

## Data supplied by the gamma certificates

For blocks of positive rank, `IsBlockPairGammaFactor` is
`IsLanglandsPairGammaFactor` (module `RankinSelberg/LanglandsGammaFactor`).
That certificate combines three parts through `rationalGammaExpression`.

- An epsilon certificate `IsLanglandsPairEpsilonFactor`. It provides
  square-integrable Langlands data with `IsLanglandsQuotient` for both
  representations. For every such pair of data, the epsilon value is the
  product of the epsilon factors of the block pairs
  (`IsSquareIntegrableDataEpsilonFactor`).
- An L-polynomial certificate `IsLanglandsPairLPolynomial`. It is defined
  through tempered Langlands data and the L-polynomial of the two standard
  modules (JPSS 1983, (9.4)).
- The same kind of certificate for the contragredient pair with the inverse
  character (`IsLanglandsDualPairLPolynomial`).

Only the epsilon certificate supplies square-integrable data directly. The
expression of the L-polynomials as products over pairs of square-integrable
blocks is the separate theorem `Langlands.RankinSelberg.squareIntegrableDataLFactor`
(JPSS 1983, Theorem (9.5)).

## Expected argument

1. The epsilon certificates of `G₁` and `G₂` give square-integrable data for
   `π_0`, `π_1` and for their contragredients. The data of `π̃_1` are
   identified with the contragredient datum of `π_1` (dual blocks in reversed
   order), and similarly for `π̃_0`.
2. By transitivity of induction, the representation induced from the two
   blocks is a quotient of the representation induced from the concatenated
   square-integrable blocks. The unnormalized intertwining integrals are
   compatible with this quotient, so the scalar of the composition descends.
3. The permutation that exchanges the two groups of blocks is a product of
   adjacent transpositions with additive lengths. The cocycle relation of the
   unnormalized integrals turns the composition of the two opposite operators
   into a product of compositions for adjacent pairs of square-integrable
   blocks. Each of these is a scalar by the square-integrable case, applied
   with certified gamma factors of the block pairs (built from block epsilon
   factors and L-polynomials, for instance by
   `exists_blockPairGammaFactor_of_factors`).
4. `squareIntegrableDataLFactor`, applied to the original pair and to the
   contragredient pair with the identified dual data, together with the
   epsilon products from step 1, writes `G₁` and `G₂` as products of the
   block-pair gamma factors of step 3. The gamma products then agree, at the
   common regular points of the open sets.

This module states the reduction and does not prove it.
