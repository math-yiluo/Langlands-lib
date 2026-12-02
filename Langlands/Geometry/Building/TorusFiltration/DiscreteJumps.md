# Geometric character congruences with discrete jumps

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal
unramified extension inside `Ω = SeparableClosure F`, and `ν` the additive
valuation `algebraicExtensionAddValuation F Ω`, normalized by `ν(ϖ_F) = 1`.
For a `K`-torus `S`, `localGeometricCharacterCongruence F S u` is the subgroup of
`S(K)` cut out by `ν(χ(s) - 1) ≥ u` for all characters `χ` of `S_Ω`. This module
shows that for Weil restrictions of `𝔾ₘ` from fields inside a finite Galois
extension `E` of `K`, these subgroups only change at depths in
`(1/[E:K]) ℤ`.

## Values on a finite Galois extension

- `exists_int_finrank_nsmul_value E hy hy0`: for `E` finite Galois over `K`
  inside `Ω` and `0 ≠ y ∈ E`, `[E:K] • ν(y)` is an integer. The norm satisfies
  `N_{E/K}(y) = ∏_{σ} σ(y)` (`Algebra.norm_eq_prod_automorphisms`), every
  `K`-embedding of `E` into `Ω` preserves `ν`
  (`MaximalUnramified.coordinateEmbedding_preserves_value`, using that the
  valuation ring of `K` is Henselian, `MaximalUnramified.valuationSubring_isHenselian`),
  and `ν` is integer-valued on `K^×`
  (`MaximalUnramified.geometricAddValuation_base`). The number of automorphisms
  is `[E:K]` (`IsGalois.card_aut_eq_finrank`).
- `le_value_iff_of_ceil_eq E hy huv`: for `y ∈ E` and `u, v ≥ 0` with
  `⌈u [E:K]⌉ = ⌈v [E:K]⌉`, `u ≤ ν(y)` holds if and only if `v ≤ ν(y)`. For
  `y = 0` both sides hold; otherwise `ν(y) = m / [E:K]` with `m ∈ ℤ`, and
  `u ≤ m/[E:K]` is equivalent to `⌈u [E:K]⌉ ≤ m` (`Int.ceil_le`).

## Functoriality

- `map_localGeometricCharacterCongruence_le f r`: homomorphisms of `K`-tori
  carry geometric character congruences into each other
  (`map_extendedCharacterCongruence_le`).
- `map_localGeometricCharacterCongruence_iso d r`: an isomorphism `d` carries
  them onto each other.
- `map_rationalPoints_comp_le a g X`: the image of a subgroup under the
  rational-point map of `a ≫ g` lies in the image under `g` of its image under
  `a` (`comp_groupHom_comp`).

## Jumps of Weil restrictions

- `weil_localGeometricCharacterCongruence_eq_of_ceil_eq D E hD hu hv huv`: let
  `D i` (`i : I`, `I` finite) be intermediate fields of `Ω/K`, finite over `K`
  and contained in `E`. For `u, v > 0` with `⌈u [E:K]⌉ = ⌈v [E:K]⌉`, the
  geometric character congruences of `Res_{(∏ D i)/K} 𝔾ₘ` at `u` and `v` are
  equal. By `InducedTorusShallow.mem_geometricCharacterCongruence_iff`, a point
  with coordinates `x_i ∈ D i` lies in the subgroup at depth `u` if and only if
  `u ≤ ν(x_i - 1)` for all `i`; each `x_i - 1` lies in `E`, so the previous
  lemma applies coordinatewise.
- `localGeometricCharacterCongruence_eq_of_iso_weil`: the same conclusion for a
  torus isomorphic to such a Weil restriction.

The file declares a local instance `piIntermediateFieldProjective`: a finite
product of intermediate fields is a projective module over the ground field,
since it has a basis.

## Source

These are the discrete jumps required of filtrations in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`), §1.6 as
replaced in the corrections of 1 November 2024
(`kaletha-prasad-2024-corrections`, PDF pp. 21–23, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`): the book
considers only totally discontinuous filtrations whose set of jumps is
discrete. For the standard filtration of an induced torus the jumps on a factor
`Res_{E'/K} 𝔾ₘ` lie in `(1/e(E'/K)) ℤ` (KP Proposition B.3.6, printed
pp. 658–659, PDF pp. 689–690). The statement with the uniform denominator
`[E:K]` and its proof through norms are derived for this Library.
