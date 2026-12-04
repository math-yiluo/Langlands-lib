# The central factors over a local field and over its maximal unramified extension

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation, and `G` a group over `F`. The enlarged building of `G`
has central factor `Hom(X^*_F(G), ℝ)` (`CentralFactor G`). The enlarged building of `G_K` over `K`
has central factor `Hom(X^*_K(G_K), ℝ)` (`IntegerValuationBuildingData.EnlargedCentral`).

In Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, the central factor over `K` is
`V(Z̃⁰_{G,K})`, the real cocharacter space of the maximal `K`-split torus `Z̃⁰_G` in the centre
of `G`. This torus is defined over `F`. The Galois group `Γ` of `K/F` acts on its `K`-cocharacters,
and the invariant ones are exactly the `F`-cocharacters of `Z̃⁰_G`, so
`V(Z̃⁰_{G,K})^Γ = ℝ ⊗ Hom_F(𝔾_m, Z̃⁰_G)` (printed p. 325). §9.2.1 lets `Γ` act on the enlarged
building `V(Z̃⁰_{G,K}) × B(G_K)`, with fixed points `V(Z̃⁰_{G,K})^Γ × B(G_K)^Γ` (printed
p. 326).

This module does not pass through central tori or Galois descent of characters. It constructs a
linear map `Hom(X^*_F(G), ℝ) → Hom(X^*_K(G_K), ℝ)` directly from norm characters. The map is
equivariant for `G(F)` and its values are fixed by the dual Galois action. These are the
properties that the restriction step of Corollary 14.7.3 uses (`DescentApartment`).

## Norm characters

`order_norm`: for a finite Galois subextension `L/F` of `K/F` and `w ∈ L^×`, the order in `K` of
`N_{L/F}(w)` is `[L : F]` times the order of `w`. The norm is the product of the Galois
conjugates of `w`, which all have the same order (`MaximalUnramified.order_galois`).

`exists_normCharacter_order`: for every rational character `ψ` of `G_K` there are `n ≥ 1` and a
rational character `χ` of `G` with `ord_F χ(g) = n · ord_K ψ(g)` for all `g ∈ G(F)`. Choose a
finite Galois `L/F` over which `ψ` is defined
(`AffineCharacterFiniteGalois.exists_finiteGalois_character`). Take `χ = N_{L/F} ∘ ψ_L`
(`Plancherel.TorusNormKernel.normCharacter`) and `n = [L : F]`. Ramification index `1` enters
through `MaximalUnramified.order_base_eq_localFieldOrder`.

## Restriction evaluations

For a split torus `i : S → G` over `F` and `v ∈ V(S)`, `restrictionEvaluation_eq_mul` shows that
`⟨χ|_S, v⟩ = n · ⟨ψ|_{S_K}, v_K⟩` whenever `ord_F χ = n · ord_K ψ` on `G(F)`. Here `v_K` is the
base change `splitCocharacterBaseChange`. For a cocharacter `c` of `S`, evaluate at
`g = i(c(ϖ))` for the chosen uniformizer `ϖ` of `F`. It has order `1` in `K`
(`order_uniformizerUnit`), which gives `latticePairing_eq_mul`. The general case follows by
induction on tensors.

## The comparison map

For a split torus `i : S → G` over `F`, let `baseChangeEvaluation S hS i` be the map
`V(S) → Hom(X^*_K(G_K), ℝ)` sending `v` to `ψ ↦ ⟨ψ|_{S_K}, v_K⟩`. Its kernel contains that of
`restrictionEvaluation i : V(S) → Hom(X^*_F(G), ℝ)` (`ker_restrictionEvaluation_le`), by norm
characters and `n ≠ 0`. If `restrictionEvaluation i` is surjective, as for a maximal split torus,
`centralComparison` is the induced linear map `Hom(X^*_F(G), ℝ) → Hom(X^*_K(G_K), ℝ)`.
`centralExtension` is the same map between the central factors.

Its characterization does not depend on `S`: `n · c'(ψ) = c(χ)` whenever
`ord_F χ = n · ord_K ψ` on `G(F)` (`mul_centralComparison`, `centralComparison_eq_of_forall`).
Consequently:

- `centralExtension_smul`: the map intertwines the action of `g ∈ G(F)` on `CentralFactor G` with
  the action of its image `g ∈ G(K)`. Both actions translate by the negative character valuations
  (`CentralFactor.smul_apply`, `EnlargedCentral.smul_apply`).
- `centralGaloisMap_centralExtension`: the image is fixed by the dual Galois action
  `centralGaloisMap`. Galois-conjugate characters have the same orders on `G(F)`
  (`order_rationalExtend_of_galois`), so `ψ` and `σ⁻¹ ψ` share the norm-character relation.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §9.2 and §9.2.1, printed
pp. 325–326 (PDF pp. 356–357), and Corollary 14.7.3, printed p. 505 (PDF p. 536).
