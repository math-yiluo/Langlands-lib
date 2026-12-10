# The alternating expansion on the ρ-cover of an elliptic Cartan subgroup

Module: `Langlands.Representation.RealReductive.EllipticRhoCoverExpansion`.

Let `G` have connected real points, `R` be of inner type, `𝔥` an elliptic Cartan subalgebra with
one-dimensional root spaces and Cartan subgroup `B`, and `P₀`, `P` positive systems of its roots.
The module turns a character formula on `B` indexed by the Weyl group `W = W(⁰G, B) = N(B)/B`
(`cartanWeylGroup`) into the signed alternating expansion on the ρ-cover of `B` for `P` required
by `HasSignedCartanNumerator` (module `DiscreteSeriesCartanCharacterStatement`).

## Main result

`hasSignedCartanNumerator_of_weylFormula`. Let `ψ` be a continuous character of `B` with
`ψ(exp Y) = e^{(λ − ρ_{P₀})(Y)}` for `Y ∈ 𝔥 ∩ ⁰𝔤`. For `n` in the normalizer of `B` put
`Ξ_{[n]}(h) = ξ_{n·ρ₀−ρ₀}(h) ψ(n⁻¹ h n)` (with `ρ₀ = ρ_{P₀}` and `ξ_{n·ρ₀−ρ₀}` the character
`rhoShiftCharacter 𝔥 P₀ (n · P₀)`), and let `D([n]) = ε_I(P, n · P)`. Suppose that a function
`Θ` on `⁰G` satisfies, at every regular `h ∈ B`,

`Θ(h) ∏_{α ∈ P₀} (1 − ξ_α(h)⁻¹) = (−1)^q Σ_{w ∈ W} D(w) Ξ_w(h)`,  `q = (dim 𝔭 − dim 𝔞_G)/2`.

Then `R.HasSignedCartanNumerator 𝔥 P₀ P Θ λ` holds: on the regular set of the ρ-cover of `P`,
`Δ_P Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` for the genuine character
`η(h, z) = z ψ(h) ξ_{ρ₀−ρ}(h)` of differential `λ`, where `ρ = ρ_P`.

## Proof

1. *The character `η`.* `η = rhoCoverCharacter 𝔥 P φ` with `φ = ψ · ξ_{ρ₀−ρ}`, a genuine
   character (`isGenuineRhoCoverCharacter_rhoCoverCharacter`). On `exp Y`, `Y ∈ 𝔥 ∩ ⁰𝔤`, the root
   characters are `ξ_α(exp Y) = e^{α(Y)}` (`cartanRootCharacter_cartanZeroExp_of_finrank_one`), so `φ` has
   differential `λ − ρ₀ + (ρ₀ − ρ) = λ − ρ` (`rhoFunctional_add_sum_sdiff`:
   `ρ_P + Σ_{Q \ P} α = ρ_Q`, from `sum_add_two_smul_sum_sdiff`). Then `η` has differential `λ`
   (`isRhoCoverDifferential_rhoCoverCharacter`).
2. *Weyl translates.* For `n` with `n · P = P'`, the Weyl translate `w · η` of `η`
   (`rhoCoverWeylTranslate`) is `(h, z) ↦ z ξ_{ρ₀−ρ}(h) Ξ_w(h)`. This follows from
   `rhoCoverWeylTranslate_eq` and the identity
   `ξ_{ρ₀−ρ}(h) ξ_{n·ρ₀−ρ₀}(h) = ξ_{n·ρ−ρ}(h) ξ_{ρ₀−ρ}(n⁻¹ h n)`
   (`rhoShiftCharacter_mul_rhoShiftCharacter`). The coefficient of `w · η` is `D(w) = ε_I(w)`.
3. *The denominators.* At a regular point `x = (h, z)` of the ρ-cover of `P`, `h` is regular
   (`isRegular_of_mem_rhoCoverRegularSet`). Under the identification of ρ-covers
   `(h, z) ↦ (h, z ξ_{ρ₀−ρ}(h))`, `weylDenominator_rhoCoverTransferMap` gives
   `Δ_P(h, z) = (−1)^{#(P₀ \ P)} z ξ_{ρ₀−ρ}(h) ∏_{α ∈ P₀} (1 − ξ_α(h)⁻¹)`, and
   `ε_I(P₀, P) = (−1)^{#(P₀ \ P)}` (`IsEllipticCartan.imaginarySignature_eq` and
   `card_sdiff_comm`). Multiplying the hypothesis by `(−1)^{#(P₀ \ P)} z ξ_{ρ₀−ρ}(h)` gives the
   expansion.

`rhoCoverExtend_eq` and `cartanZeroExp_mem_cartanSubgroup` are auxiliary facts: the extension
`rhoCoverExtend F` of a function `F` on the ρ-cover to `⁰G × ℂ` takes the value `F y` at the
coordinates of a point `y` of the ρ-cover, and `exp(𝔥 ∩ ⁰𝔤)` lies in `B`.
