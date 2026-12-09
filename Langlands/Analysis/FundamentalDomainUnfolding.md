# Unfolding sums over cosets and vanishing by fibre averages

Module `Langlands.Analysis.FundamentalDomainUnfolding`, namespace
`Langlands.Analysis.FundamentalDomainUnfolding`.

The module contains two measure-theoretic tools for integrals over fundamental domains of countable
subgroups of a measurable group: the unfolding of a sum over cosets, and a vanishing criterion by
averages over the fibres of a subgroup. Both are standard tools in the theory of Eisenstein
series; the module proves them in the generality in which
`Langlands.Covering.GenuineCuspidalPairingVanishing` and
`Langlands.Covering.GenuineCuspidalOrbitVanishing` use them on covers of `GL_r(𝔸_K)`.

## Unfolding

Setting (section `Unfolding`): a group `H` with a measurable multiplication, a left-invariant
measure `μ`, countable subgroups `Λ' ≤ Λ` (`hle`), a fundamental domain `D` of `Λ`
(`IsFundamentalDomain Λ D μ`), a measurable set `D'` that is a *strict* fundamental domain of `Λ'`
(every `x` has exactly one `λ' ∈ Λ'` with `λ' x ∈ D'`), and elements `rep i ∈ Λ`, `i ∈ ι`.

### Definitions

- `repProduct Λ Λ' hle rep hrep (λ', i) = λ' · rep i`, as an element of `Λ`.
- `foldIndex Λ' hD' rep x i`: the unique `λ' ∈ Λ'` with `λ' · rep i · x ∈ D'`.

### Results

- `foldIndex_mem`, `foldIndex_unique`: the defining property and the uniqueness of `foldIndex`.
- `tsum_indicator_eq`: if `repProduct` is bijective (the products `λ' · rep i` enumerate `Λ`
  without repetition) and `Ψ` is left `Λ'`-invariant, then for every `x`,
  `∑_{λ ∈ Λ} 1_{D'} Ψ (λ x) = ∑_i Ψ (rep i · x)`, for values in any commutative topological monoid.
- `setLIntegral_tsum_rep_eq`: for such `rep` and a measurable left `Λ'`-invariant
  `Ψ : H → [0, ∞]`, `∫_D ∑_i Ψ (rep i · x) dμ = ∫_{D'} Ψ dμ`.
- `setIntegral_tsum_rep_eq`: for a measurable left `Λ'`-invariant `Ψ : H → ℂ` with
  `∫_D ∑_i ‖Ψ (rep i · x)‖ dμ < ∞`, the function `Ψ` is integrable on `D'` and
  `∫_D ∑_i Ψ (rep i · x) dμ = ∫_{D'} Ψ dμ`.
- `bijective_repProduct_map`: if `f : G →* H` is injective, `T ≤ S` are subgroups of `G`, and the
  elements `rep₀ i ∈ S` are such that every element of `S` is `t · rep₀ i` for a unique pair
  `(t, i)` with `t ∈ T`, then `repProduct` is bijective for `Λ = f(S)`, `Λ' = f(T)` and
  `rep = f ∘ rep₀`.

### Proofs

`tsum_indicator_eq` reindexes the sum over `Λ` by `repProduct` and observes that the summand at
`(λ', i)` vanishes unless `λ' = foldIndex x i`; the sum over `Λ' × ι` therefore reduces to the sum
over `i` of `Ψ (foldIndex x i · rep i · x) = Ψ (rep i · x)`. `setLIntegral_tsum_rep_eq` writes
`∫_{D'} Ψ` as `∫_H 1_{D'} Ψ`, applies `IsFundamentalDomain.lintegral_eq_tsum''` for `D`, exchanges
the sum and the integral (`lintegral_tsum`) and uses `tsum_indicator_eq` pointwise.
`setIntegral_tsum_rep_eq` applies the `[0, ∞]` identity to `‖Ψ‖` to get integrability on `D'`, and
then the same chain of identities for Bochner integrals, the exchange of sum and integral being
justified by the finiteness hypothesis. `bijective_repProduct_map` transports the decomposition
`S = ⊔_i T · rep₀ i` along the injective homomorphism `f`.

## Vanishing by fibre averages

Setting (section `FibreAverage`):

- groups `H` and `V`, each with a σ-algebra for which multiplication and inversion are measurable
  (`MeasurableMul₂`, `MeasurableInv`);
- a left-invariant s-finite measure `μ` on `H`, a countable subgroup `Λ ≤ H` and a measurable
  strict fundamental domain `D` of `Λ` (every `x` has exactly one `λ ∈ Λ` with `λ x ∈ D`);
- a measurable injective homomorphism `j : V →* H` and a subgroup `Γ ≤ V` with `j(Γ) ⊆ Λ`;
- a left-invariant, inversion-invariant s-finite measure `ν` on `V`;
- for every `λ ∈ Λ`, a map `cj λ : V → V` with `j (cj λ v) = λ · j v · λ⁻¹`, mapping `Γ` into `Γ`
  and preserving `ν` (`MeasurePreserving (cj λ) ν ν`);
- a measurable fundamental domain `C` of `Γ` in `V` for `ν`.

The Library module `Langlands.Analysis.FundamentalDomainFibreAverage` proves the identity
`setLIntegral_fibreAverage` for measurable `[0, ∞]`-valued left `Λ`-invariant functions `F`:
`∫_D ∫_C F (j v · g) dν(v) dμ(g) = ν C · ∫_D F dμ`.

### Results

- `integral_prod_fibre_of_nonneg`: let `u : H → ℝ` be measurable, nonnegative and left
  `Λ`-invariant, with `∫⁻_D ENNReal.ofReal (u g) dμ < ∞`, and suppose `ν C < ∞`. Then
  `(g, v) ↦ u (j v · g)` is integrable on `D × C` (for `μ|_D ⊗ ν|_C`) and
  `∫_{D × C} u (j v · g) = (ν C).toReal · ∫_D u dμ`.
- `integral_prod_fibre`: the same conclusion for a measurable left `Λ`-invariant `u : H → ℝ` that
  is integrable on `D` (`IntegrableOn u D μ`), again with `ν C < ∞`.
- `setIntegral_eq_zero_of_fibreAverage_eq_zero`: let `Φ : H → ℂ` be measurable, left
  `Λ`-invariant and integrable on `D`, with `∫_C Φ (j v · g) dν(v) = 0` for every `g`. If
  `0 < ν C < ∞`, then `∫_D Φ dμ = 0`.

### Proofs

`integral_prod_fibre_of_nonneg` applies `setLIntegral_fibreAverage` to `ENNReal.ofReal ∘ u`, reads
the iterated integral as an integral over `D × C` (Tonelli) and converts it to Bochner integrals,
the finiteness of the right side giving integrability on `D × C`.
`integral_prod_fibre` splits `u` into its positive and negative parts. In
`setIntegral_eq_zero_of_fibreAverage_eq_zero`, the real and imaginary parts of `Φ` are treated
alike: for such a part `u`, `integral_prod_fibre` and Fubini on `D × C` give
`(ν C).toReal · ∫_D u = ∫_D ∫_C u (j v · g) dν dμ`, and the inner integral is the corresponding
part of `∫_C Φ (j v · g) dν = 0`. Since `(ν C).toReal ≠ 0`, both parts of `∫_D Φ` vanish.
