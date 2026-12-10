# Weyl translates on the ρ-cover of a θ-stable Cartan subgroup

Let `R` be a linear real reductive group of inner type (`hI : R.IsInnerType`), `𝔥` a θ-stable
Cartan subalgebra (`hh : R.IsThetaStableCartan 𝔥`) with Cartan subgroup `B = cartanSubgroup 𝔥` of
`⁰G`, and `P` a positive system of roots (`hP : R.IsCartanPositiveSystem 𝔥 P`). For `n` in the
normalizer `N` of `B` in `⁰G`, `rhoCoverWeylTranslate` (module
`DiscreteSeriesCartanCharacterStatement`) defines the Weyl translate of a function `F` on the
ρ-cover `B̃ = rhoCover 𝔥 P` by

`(n · F)(h, z) = F(n⁻¹ h n, z ξ_{ρ'−ρ}(h))`, with `P' = n · P` and
`ξ_{ρ'−ρ} = ∏_{α ∈ P' \ P} ξ_α`.

The module proves:

- `rhoCoverWeylTranslate_eq`: `n · F = F ∘ rhoCoverWeylHom n`, where `rhoCoverWeylHom hI hh hP n`
  is the group endomorphism `(h, z) ↦ (n⁻¹ h n, z ξ_{ρ'−ρ}(h))` of `B̃`, continuous
  (`continuous_rhoCoverWeylHom`). In particular the translate of a continuous character of `B̃` is
  a continuous character.
- `rhoCoverWeylHom_mul`: `rhoCoverWeylHom (n₀ n) = rhoCoverWeylHom n ∘ rhoCoverWeylHom n₀`, so
  `(n₀ n) · F = n₀ · (n · F)`; `rhoCoverWeylHom_one`: `rhoCoverWeylHom 1` is the identity.
- `imaginarySignature_image_mul`: `ε_I(P, n₀ n · P) = ε_I(P, n₀ · P) ε_I(P, n · P)` for the
  imaginary signature `ε_I(P, P') = (−1)^{#(imaginary roots in P' \ P)}` (`imaginarySignature`,
  module `InvariantIntegralRegularityStatement`).

Here `n · β = β ∘ Ad(n)⁻¹|_𝔥` is `normalizerTransport hI hh n β`, the transport of the module
`CartanRootTransport` for `n ∈ N` (`conjSubalgebra_eq_of_mem_normalizer`: `Ad(n) 𝔥 = 𝔥`), and
`n · P` is the image of `P`; `isConjugatePositiveSystem_iff_eq_image_normalizerTransport` shows
that `IsConjugatePositiveSystem 𝔥 n P P'` holds exactly for `P' = n · P`.

## Other results

- Folding products over roots: if `f` maps functionals on `𝔥` to a commutative group and
  `f(−α) = f(α)⁻¹` for `α ∈ P`, then for every finite set `S` of roots
  `∏_{β ∈ S} f(β) = ∏_{α ∈ P} f(α)^{[α ∈ S] − [−α ∈ S]}` (`prod_eq_prod_zpow`). For positive
  systems `Q, Q', Q''` this gives
  - `prod_sdiff_eq_prod_zpow`: `∏_{Q' \ Q} f = ∏_{α ∈ P} f(α)^{[α ∈ Q'] − [α ∈ Q]}`;
  - `prod_sdiff_mul_prod_sdiff`, the cocycle identity
    `∏_{Q' \ Q} f · ∏_{Q'' \ Q'} f = ∏_{Q'' \ Q} f`;
  - `prod_sdiff_swap`: `∏_{Q \ Q'} f = (∏_{Q' \ Q} f)⁻¹`;
  - `prod_mul_prod_sdiff_sq`: `∏_Q f · (∏_{Q' \ Q} f)² = ∏_{Q'} f`, the identity
    `2ρ + 2(ρ' − ρ) = 2ρ'` in multiplicative form.
- `imaginaryRootSign` (`−1` on imaginary roots, `1` on other functionals) and
  `imaginarySignature_eq_prod`: `ε_I(P, P') = ∏_{α ∈ P' \ P} imaginaryRootSign α`.
- `daggerLie_mem_of_isThetaStableCartan`: a θ-stable Cartan subalgebra is stable under `†`.
- `cartanConj n`: the continuous endomorphism `h ↦ n⁻¹ h n` of `B`, with
  `cartanConj (n₀ n) = cartanConj n ∘ cartanConj n₀`.
- `cartanRootCharacter_normalizerTransport`: `ξ_{n·β}(h) = ξ_β(n⁻¹ h n)`;
  `imaginaryRootSign_normalizerTransport`; `normalizerTransport_mul`:
  `(n₀ n) · β = n₀ · (n · β)`.
- `rhoShiftCharacter P P' = ∏_{α ∈ P' \ P} ξ_α`, a continuous character of `B`, and
  `weylConjHom`, the endomorphism `(h, z) ↦ (n⁻¹ h n, z ξ_{ρ'−ρ}(h))` of `B × ℂˣ`.

## Proof

`prod_eq_prod_zpow`: every root in `S` is `α` or `−α` for a unique `α ∈ P`, so the product over
`S` regroups as `∏_{α ∈ P} (f(α) if α ∈ S) · (f(−α) if −α ∈ S)`, and `f(−α) = f(α)⁻¹`. For
`S = Q' \ Q` and a root `α`, `−α ∈ Q'` exactly when `α ∉ Q'` (likewise for `Q`), so the exponent
`[α ∈ Q' \ Q] − [−α ∈ Q' \ Q]` equals `[α ∈ Q'] − [α ∈ Q]`. The cocycle identity, the swap and the
square identity follow by adding exponents.

The root characters satisfy `ξ_{−α} = ξ_α⁻¹` (`cartanRootCharacter_neg`, module
`CartanRootCharacterDuality`, applicable since `𝔥` is `†`-stable), and the sign function
satisfies the same rule because `−α` is imaginary exactly when `α` is. So the folding results
apply to both.

`imaginarySignature_image_mul`: by the cocycle identity for `Q = P`, `Q' = n₀ · P`,
`Q'' = n₀ n · P = n₀ · (n · P)`, the sign product over `n₀ n · P \ P` is the product over
`n₀ · P \ P` times the product over `n₀ · (n · P) \ n₀ · P`. The transport `β ↦ n₀ · β` is
injective and preserves imaginary roots, so the last product is the one over `n · P \ P`.

`rhoCoverWeylHom`: for `(h, z) ∈ B̃`, `(z ξ_{ρ'−ρ}(h))² = ξ_{2ρ}(h) ξ_{ρ'−ρ}(h)² = ξ_{2ρ'}(h)` by the
square identity, and `ξ_{2ρ'}(h) = ∏_{β ∈ P} ξ_{n·β}(h) = ξ_{2ρ}(n⁻¹ h n)` by the transport of
root characters; so `weylConjHom` maps `B̃` into `B̃`, and `rhoCoverWeylHom n` is its
restriction. It is continuous because `cartanConj n` and the root characters are
(`continuous_cartanRootCharacter`, module `CartanRootCharacterContinuous`).

`rhoCoverWeylTranslate_eq`: after replacing `P'` by `n · P`, the point at which `n · F` evaluates
`F` (through `rhoCoverExtend`) is the image of `(h, z)` under `rhoCoverWeylHom n`, which lies in
`B̃`.

`rhoCoverWeylHom_mul`: the first coordinates agree by `cartanConj_mul`. For the second, the
cocycle identity with `Q = P`, `Q' = n₀ · P`, `Q'' = n₀ · (n · P)` and the transport of root
characters give `ξ_{ρ(n₀ n · P) − ρ}(h) = ξ_{ρ(n₀ · P) − ρ}(h) · ξ_{ρ(n · P) − ρ}(n₀⁻¹ h n₀)`, which
is the second coordinate of `rhoCoverWeylHom n (rhoCoverWeylHom n₀ (h, z))`.
`rhoCoverWeylHom_one` holds since `1 · P = P`, so `P' \ P` is empty.
