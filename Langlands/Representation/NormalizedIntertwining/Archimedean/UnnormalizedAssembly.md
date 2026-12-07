# Presentations of `M(σ, π, ·)` from the principal series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAssembly`.

The module derives the existence of presentations of the unnormalized intertwining operators
(`UnnormalizedPresentationExistenceFor F`, module `UnnormalizedExistence`) from four inputs:

- `PrincipalSeriesDistributionQuotientFor F` (module `PrincipalSeriesDistributionQuotient`):
  every irreducible admissible block `π_i` of `GL_{n_i}(F)` is the image, on `K`-finite vectors,
  of a principal series `PS(χ_i)` under a finite combination of right derivatives along
  skew-hermitian words integrated against finite measures on `K_{n_i}`;
- `InducedDistributionQuotientFor F` (module `InducedDistributionQuotient`): for such data, the
  Levi product transform `Q = leviDistributionTransform B D c ν` maps the principal series
  `I(π̃, s̃)_K` of `GL_N(F)` induced from the characters `χ^i_a` of the coordinates onto `I(π, s)_K`
  and commutes with the right derivatives;
- `IntertwiningMajorantIntegrabilityFor F` (module `UnnormalizedExistenceInputs`): functions on
  `GL_N(F)` bounded by `∏_i |det m_i|_F^{λ_i + ρ_i} ‖m‖_H^{c₀}` on `M U K` (normalized absolute
  value `|·|_F`, `unitHeight` `‖·‖_H`) have integrable intertwining integrands once `λ_i - λ_j` is
  large on the inversions of `σ`;
- `PrincipalSeriesPresentationExistenceFor F` (module `UnnormalizedExistenceInputs`): the
  existence statement for block shapes with all blocks of size one.

## Main statements

- `unnormalizedPresentationExistenceFor_of_inputs F hsm hIDQ hD hS1 hS2`: for an `RCLike` field `F`
  with a Borel σ-algebra on which every continuous multiplicative function `η : Fˣ → ℂ` with
  `η 1 = 1` is a smooth character of polynomial growth (`hsm`, with `IsSmoothCharacter` from
  module `GLOneCharacterBlock`), the four inputs over `F` imply
  `UnnormalizedPresentationExistenceFor F`.
- `unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient hD`:
  `PrincipalSeriesDistributionQuotient` (for both `ℝ` and `ℂ`) implies
  `UnnormalizedPresentationExistence`. The other three inputs are proved in the Library:
  `inducedDistributionQuotient` (module `InducedDistributionQuotientProof`),
  `intertwiningMajorantIntegrability` (module `IntertwiningMajorantIntegrabilityProof`) and
  `principalSeriesPresentationExistence_real`, `principalSeriesPresentationExistence_complex`
  (module `PrincipalSeriesPresentation`).

## Proofs

`unnormalizedPresentationExistenceFor_of_inputs`. Fix `μ`, a block shape `B` of `N`, irreducible
admissible blocks `π` and a permutation `σ`, and give `K_n = unitaryCompact F n` its Borel
σ-algebra. Premise D gives, for each block `i`, characters `χ^i_a` (`a ∈ ℕ`) of `Fˣ` and data
`(D_i, c_i, ν_i)`.

1. Singleton blocks. For a coordinate `p` at position `a` of block `i`, let `η_p = χ^i_a`; by `hsm`
   it is a smooth character. Put `π̃_p = characterBlock η_p`, the block of `GL_1(F)` spanned by
   `η_p ∘ det`. The characters `χ̃_p = η_p ∘ det` describe it: every `K`-finite `v` satisfies
   `v(g) = χ̃_p(g) v(1)` (`characterBlock_apply`). For the permuted blocks `σ̃π̃` use
   `χ̃'_p = χ̃_{σ̃⁻¹ p}`.
2. Levi quotients. `InducedDistributionQuotientFor F` applied to `(B, π, χ, D, c, ν, π̃)` gives
   `IsLeviQuotient B π π̃ D c ν`. Applied to the permuted data `(σB, σπ, χ∘σ⁻¹, D∘σ⁻¹, c∘σ⁻¹,
   ν∘σ⁻¹, σ̃π̃)` it gives the Levi quotient for `σB`. Its hypothesis on the singleton blocks holds
   because `σ̃⁻¹` carries position `a` of block `i` of `σB` to position `a` of block `σ⁻¹ i` of
   `B` (`coordinateBlock_blockPermutation_inv`, `position_blockPermutation_inv`, module
   `TransferCombinatorics`).
3. Majorants. The `K`-finite vectors of `π̃_p` are the multiples of `η_p ∘ det`
   (`kFinite_characterBlock`). With `C_p`, `α_p` from the growth bounds of the `η_p`, the
   characters satisfy `|η_p(a)| ≤ (∑_q |C_q|) |a|^{α_p}`. Then `exists_integrable_leviSupMajorant`
   (module `LeviMajorantIntegrability`) gives the hypothesis `hmaj` of the transfer for every
   length bound.
4. Presentation. `hS2` gives a presentation `P̃` of `M(σ̃, π̃, ·)`, since the blocks `π̃_p` are
   irreducible admissible (`isIrreducibleAdmissible_characterBlock`). Then
   `exists_unnormalizedPresentation_of_leviQuotient` (module `PresentationTransfer`) gives a
   presentation of `M(σ, π, ·)`.

`unnormalizedPresentationExistence_of_principalSeriesDistributionQuotient` applies the first
theorem over `ℝ` and over `ℂ`. There `hsm` is `isSmoothCharacter_real`, respectively
`isSmoothCharacter_complex` (module `GLOneCharacterBlock`); `hIDQ` and `hS1` are the components of
`inducedDistributionQuotient` and `intertwiningMajorantIntegrability`; `hD` is the corresponding
component of the hypothesis; and `hS2` is `principalSeriesPresentationExistence_real`,
respectively `principalSeriesPresentationExistence_complex`.
