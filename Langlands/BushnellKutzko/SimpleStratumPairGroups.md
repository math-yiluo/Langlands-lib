# Unit groups attached to two lattice chains

This module collects the group-theoretic comparisons between two simple strata
`[𝔄ᵢ, nᵢ, 0, β]` with the same element that Bushnell–Kutzko (1993), (5.1.14)–(5.1.17), printed
pp. 163–164, use.

## Generic index lemmas

- `relIndex_sup_of_le_normalizer`: if `U` normalizes `J`, then `[U ⊔ J : J] = [U : U ∩ J]`.
  This is the second isomorphism theorem inside the normalizer of `J`.
- `groupIndexRatio_eq_of_ge` gives `(K₁ : K₂) = [Z : K₂] / [Z : K₁]` when both subgroups
  have finite index in `Z`.
- For the comparison in (5.1.17), let `J₁` and `J₂` have finite index in `Γ` and let
  `U₂ ≤ Γ` normalize `J₁`. Put `U₁ = J₁ ∩ U₂`. If `d₁ (U₁ : U₂) = d₂ (J₁ : J₂)`, then
  `relIndex_mul_eq_of_groupIndexRatio` gives `[Γ : J₂] d₂ = [Γ : U₂ J₁] d₁` and
  `[Γ : U₂ J₁]` is finite.

## Lattice chains

- `LatticeChain.unitFiltration_zero_le_of_order_le`: `𝔄₁ ⊆ 𝔄₂` gives `U(𝔄₁) ⊆ U(𝔄₂)`.
- `relativeUnitFiltration_one_le_simpleJGroup_one`: the relative units of depth one belong to
  `J¹(β, 𝔄)` by the centralizer summand of its defining lattice.
- `simpleJGroup_one_inf_centralizerUnitGroup`: `J¹(β, 𝔄) ∩ B^× = U¹(𝔅)`.
- `relativeUnitFiltration_le_normalizer_simpleJGroup`: when `𝔄₂ ⊆ 𝔄₁` and the normalizer of the
  relative order of the first chain normalizes `J¹(β, 𝔄₁)`, every `U^m(𝔅₂)` normalizes
  `J¹(β, 𝔄₁)`.

## The degree identity

`relIndex_simpleJGroup_mul_dimension_eq` assumes `𝔄₂ ⊆ 𝔄₁` and `𝔓₁ ⊆ 𝔓₂`, and natural numbers
with `dᵢ² = (J¹ᵢ : H¹ᵢ)`. It proves
`[U¹(𝔄₂) : J¹₂] d₂ = [U¹(𝔄₂) : U¹(𝔅₂) J¹₁] d₁`, with both indices finite. This is the comparison
(5.1.17) of Bushnell–Kutzko. The proof applies `dimension_mul_groupIndexRatio_eq` (their
(5.1.2)) and the bookkeeping lemma above, with `Γ = U¹(𝔄₂)`. The carrier formulas and
normalizer property come from the published `simpleStratumGroupProperties`.
