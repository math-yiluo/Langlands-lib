# From the compact-Cartan formula on `⁰G` to the signed numerator on the ρ-cover of `G`

Module: `Langlands.Representation.RealReductive.ZeroGroupNumeratorTranscription`.

Let `R : RealReductiveGroup 𝔸 G` have connected real points (so `R` is of inner type, and
`R₀ = R.zeroReductive hR` is the real reductive structure on `⁰G`), let `⁰G` be connected, `𝔥` an
elliptic Cartan subalgebra of `𝔤` with positive systems `P` and `P₀`, and `𝔱 ⊆ 𝔥` a compact
Cartan subalgebra of `⁰𝔤` for `R₀`. The module shows that Harish-Chandra's formula on the compact
Cartan subgroup of `𝔱`, in the form `IsCompactCartanCharacterFormula` (module
`LimitOfDiscreteSeriesCartanNumeratorReductionStatement`), becomes the signed alternating
expansion `HasSignedCartanNumerator` on the ρ-cover of the Cartan subgroup `B` of `𝔥`, provided
the three statements of `DiscreteSeriesCartanParameterReductionStatement` hold:
`EllipticCartanSubgroupExpStatement R`, `EllipticCartanWeylSignStatement R` and
`CartanRootSpaceFinrankStatement R`. These are hypotheses of the results; the module does not
prove them.

## Main results

- `zeroGroupNumeratorTranscription R hI1 hI2 hI3`: given the three statements, for connected
  real points, connected `⁰G`, `𝔥`, `P`, `P₀` and `𝔱` as above, if `Θ` satisfies
  `R₀.IsCompactCartanCharacterFormula 𝔱 λ₀ Δ` on `⁰G` and `Δ` is the set of restrictions to `𝔱`
  of the elements of `P₀`, then there is a form `λ` on `𝔥` restricting to `λ₀` on `𝔱` with
  `R.HasSignedCartanNumerator 𝔥 P₀ P Θ λ`:
  `Δ_P Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` on the regular set of the ρ-cover of `P`, for a
  genuine character `η` of differential `λ`.
- `RealReductiveGroup.hasSignedCartanNumerator_of_compactCartanCharacterFormula`: the same result
  with the hypotheses as separate arguments.
- Auxiliary results: `eq_coe_image_comp_zeroCartanInclusion` (`Δ` is the image of `P₀` under
  `α ↦ α ∘ ι`), `injOn_comp_zeroCartanInclusion` (restriction to `𝔱` is injective on `P₀`),
  `rho_apply_eq_rhoFunctional` (`ρ_Δ = ρ_{P₀} ∘ ι`), and
  `adjoint_zeroReductive_mem_of_mem_normalizer` (an element of the normalizer of `B` in `⁰G` maps
  `𝔱` into itself).

## Proof

The formula provides characters `ξ_w` of the compact Cartan subgroup `B₀` of `𝔱`, indexed by its
compact Weyl group, with `ξ_{[n]}` of differential `n · λ₀ − ρ_Δ` on `exp 𝔱`, signs
`d([n]) = det(Ad(n)|_𝔱)`, and characters `ζ_α` of `B₀` on the root spaces of `−α`, `α ∈ Δ`.
The proof applies `hasSignedCartanNumerator_of_weylFormula` (module
`EllipticRhoCoverExpansion`), with the following data.

1. *Groups.* `B = B₀` (`cartanSubgroup_eq_compactCartanSubgroup`), and the Weyl groups
   `N(B)/B` and `N(B₀)/Z(B₀)` correspond (`cartanWeylGroupEquiv`, written `φ`).
2. *The form `λ` and the character `ψ`.* `λ = λ₀ ∘ g` for a left inverse `g` of the injective
   inclusion `ι : 𝔱 → 𝔥`, so `λ ∘ ι = λ₀`. The character `ψ` of `B` is `ξ_1` transported along
   `B = B₀`. Since exponentials of `𝔥 ∩ ⁰𝔤` are exponentials of `𝔱` and `ρ_Δ = ρ_{P₀} ∘ ι`, `ψ`
   has differential `λ − ρ_{P₀}` on `exp(𝔥 ∩ ⁰𝔤)`.
3. *Weyl translates.* Put `Ξ_w = ξ_{φ(w)}` on `B`. By `EllipticCartanSubgroupExpStatement`,
   every `h ∈ B` is `exp Y` with `Y ∈ 𝔥 ∩ ⁰𝔤`, so a character of `B` is determined by its
   differential. For `n` in the normalizer, `n⁻¹ h n = exp(Ad(n)⁻¹ Y)`, the ρ-shift character
   `ξ_{n·ρ₀−ρ₀}` takes the value `e^{Σ_{α ∈ n·P₀ \ P₀} α(Y)}` at `exp Y` (with
   `cartanRootCharacter_cartanZeroExp_of_finrank_one`, which uses `CartanRootSpaceFinrankStatement`), and
   `ρ_{P₀}(Ad(n)⁻¹ Y) = ρ_{P₀}(Y) + Σ_{n·P₀ \ P₀} α(Y)`. Comparing values at `exp Y` gives
   `Ξ_{[n]}(h) = ξ_{n·ρ₀−ρ₀}(h) ψ(n⁻¹ h n)`.
4. *Signs.* `D(w) = d(φ(w)) = det(Ad(n)|_𝔱) = det(Ad(n)|_𝔥)`
   (`det_adjoint_restrict_eq_zeroReductive`), and this equals `ε_I(P, n · P)` by
   `EllipticCartanWeylSignStatement`.
5. *The formula.* At a regular `h ∈ B`: `h` is regular for `R₀` as well
   (`isRegular_zeroReductive_iff`); `ζ_{α ∘ ι}(h) = ξ_{−α}(h) = ξ_α(h)⁻¹` for `α ∈ P₀`
   (`eq_cartanRootCharacter_of_rootSpace` for the root `−α`), and the product over `Δ` is the
   product over `P₀` because restriction is injective on `P₀`; the sign exponents of `R₀` and `R`
   agree (`signExponent_zeroReductive`); and the sum over the compact Weyl group is the sum over
   `W(⁰G, B)` through `φ`. So the formula on `⁰G` becomes the hypothesis of
   `hasSignedCartanNumerator_of_weylFormula`, which gives `HasSignedCartanNumerator`.
