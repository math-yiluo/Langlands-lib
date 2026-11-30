# The Moy–Prasad isomorphism for tori over the base field

This module belongs to the Library's Kaletha–Prasad Bruhat–Tits development. It
defines the Lie filtration of a torus over a nonarchimedean local field and
states the torus case of KP Theorem 13.5.1 (1) (Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach*, 2023, §13.5, printed p. 474) over the base field. Its
only proofs are the two unfolding lemmas `torusBaseChangeLie_apply` (`rfl`) and
`mem_minimalCongruentBaseLie` (`Iff.rfl`).

## Setting

`F` is a nonarchimedean local field, `K = F^ur` (`inertiaFixedField F`) its
maximal unramified extension with valuation ring `O`
(`fixedFieldIntegers F`), and `S` a torus over `F` (`hS : IsTorus S.toGrp`).
`T = S_K` is `torusUnramifiedBaseChange F S`, a torus over `K` by
`IsTorus.baseChange hS`. Over `K` the Library defines the minimal congruent
filtrations: the point filtration `T(K)_r = minimalCongruentPoints F T hT r` and
the Lie filtration `𝔱(K)_r = minimalCongruentLie F T hT r`, an `O`-submodule of
the generic Lie algebra `GenericLie O T` (module
`Langlands.Geometry.Building.TorusFiltration.Lie`). Over `F` it defines the point
filtration `S(F)_r = minimalCongruentBasePoints F S hT r` (module
`Langlands.Geometry.Building.TorusFiltration.Points`), the inverse image of
`T(K)_r` under the extension of scalars `S(F) → T(K)`.

## Definitions

- `torusBaseChangeLie F S : GenericLie 𝒪[F] S →+ GenericLie O T` is base change
  of Lie algebras `Lie(S) → Lie(S_K)`, namely `GenericLie.baseChangeMap` for
  `𝒪[F] → O` and `F → K` (module
  `Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension`).
  `torusBaseChangeLie_apply` unfolds it.
- `minimalCongruentBaseLie F S hS r : AddSubgroup (GenericLie 𝒪[F] S)` is the
  Lie filtration `𝔰_r`: the vectors of `Lie(S)` whose base change lies in
  `𝔱(K)_r`. `mem_minimalCongruentBaseLie` restates membership.

These follow KP's passage from `K` to the base field. For the points, the
authors' corrections of 1 November 2024 (p. 50) add to KP Definition B.10.8 the
clause (4) `T(k)_r = T(K)_r ∩ T(k)`, which is `minimalCongruentBasePoints`. For
the Lie algebra, KP §13.3.1 (printed p. 470) define the lattice at depth `r` as
the Lie algebra of the integral model at depth `r`, and §13.3.3 (printed p. 470)
describe it as the `Gal(K/k)`-fixed part of the corresponding lattice over `K`.
Base change embeds `Lie(S)` into `Lie(S_K)`, with image the `Gal(K/F)`-fixed
vectors, so that fixed part of `𝔱(K)_r` is `𝔱(K)_r ∩ Lie(S)`, the inverse image
`minimalCongruentBaseLie`. The module defines `𝔰_r` as this inverse image; it
does not prove the description by fixed vectors.

## The statement

`MinimalCongruentBaseMoyPrasadStatement` says the following. Let `S` be a torus
over `F` with `S` and `S_K` affine, and let `0 < r ≤ s`. Assume one of the three
conditions that KP §13.5 imposes before Theorem 13.5.1, for `G = S`:

1. `S_K` is weakly induced and `s ≤ 2r`. Weakly induced is KP Definition B.6.2
   in the form of `IsWeaklyInducedTorus F T`: `T` becomes an induced torus over
   a finite tamely ramified extension of `K` inside `F^sep`.
2. `r = r₀ + n` with `0 ≤ r₀ < 1` and `n` a positive integer, and
   `s ≤ r₀ + 2n`.
3. `s ≤ 2r ≤ r + 1`.

Then `HasMoyPrasadQuotientIso (S(F)_r) (S(F)_s) (𝔰_r) (𝔰_s)`: some surjective
homomorphism from `S(F)_r` to the quotient of `𝔰_r` by `𝔰_s ∩ 𝔰_r` has kernel
`S(F)_s ∩ S(F)_r`. Both filtrations decrease, as inverse images of the
decreasing filtrations `minimalCongruentPoints` and `minimalCongruentLie`
(`minimalCongruentPoints_antitone`, `minimalCongruentLie_antitone`). For
`r ≤ s` the two intersections are therefore `𝔰_s` and `S(F)_s`, and the
conclusion says `S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s` as abstract abelian groups.

For a torus `G = S` the maximally split maximal torus of `G_K` in KP's
condition (1) is `S_K` itself. The general form of the three conditions is
`MoyPrasadAlternative` (module
`Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement`), written with
`HasWeaklyInducedMaximallySplitTorus`. The present statement names `S_K`
directly.

The statement asks for an isomorphism over `F` only. It does not state the
compatibility with unramified extensions in KP Theorem 13.5.1 (1), nor the
functoriality of KP Theorem 13.5.1 (2).

## Proof

This module states the theorem and does not prove it. KP prove it on printed
pp. 475–476. Under condition (2) they apply Proposition A.5.19 to the integral
model at depth `r₀`. Under conditions (1) and (3) they construct the
isomorphism over `K` and descend it to the base field. The isomorphism over `K`
is `Gal(K/F)`-equivariant. The vanishing of `H¹(Gal(K/F), G(K)_{x,s})` and of
`H¹(Gal(K/F), 𝔤(K)_{x,s})` identifies the fixed points of the two quotients
over `K` with the quotients over the base field. For a torus the isomorphism
over `K` comes from KP Proposition B.6.9 under condition (1) and from
Proposition B.10.17 under condition (3).
