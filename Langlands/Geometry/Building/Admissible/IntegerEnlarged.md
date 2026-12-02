# Enlarged buildings for an integer-valued valuation (KP §4.3)

This module defines the enlarged building of KP Definition 4.3.2 for building data
`B : IntegerValuationBuildingData v G` over a field `k` with an integer-valued valuation `v`
(the Library's building data over the maximal unramified extension `F^ur` of a nonarchimedean
local field, `MaximalUnramified.BuildingData`, and over finite extensions of it are of this
kind). The Library's enlarged building `KPEnlargedBuilding` is defined for building data over a
nonarchimedean local field; this module gives the same construction for an integer-valued
valuation. It contains definitions and one definitional lemma; it proves nothing else.

## Definitions

- `EnlargedCentral v G` is the real vector space `Hom(X^*_k(G), ℝ)` of additive maps from the
  rational characters of `G` to `ℝ`, a type synonym of `rationalCharacters G →+ ℝ` carrying the
  action of `G(k)` described below. `EnlargedCentral.equiv` is the identity identification.
- `valuationHom v G : G(k) → V(A_G)` is the valuation homomorphism
  `ω_G(g)(χ) = ord_v(χ(g))`, the Library's `realCharacterValuation v G` (corrected KP (2.6.3):
  the character coordinate is the positive order of the field).
- `g ∈ G(k)` acts on `EnlargedCentral v G` by `c ↦ c - ω_G(g)` (`EnlargedCentral.smul_apply`).
  This is the action of KP §4.3 before Definition 4.3.2, `⟨gλ, χ⟩ = ⟨λ, χ⟩ - ω(χ(g))`, with
  `V(A_G) = ℝ ⊗ X_*(A_G)` identified with `Hom(X^*_k(G), ℝ)` by restriction of characters (the
  map `V(A_G) → V(G/G_der)` of KP §4.3 is bijective). It has the same sign as the Library's
  central action over a local field (`CentralFactor.smul_apply`).
- `B.EnlargedBuilding = B.ReducedBuilding × EnlargedCentral v G` with the diagonal action of
  `G(k)` (KP Definition 4.3.2), and `B.EnlargedApartment = B.Apartment × EnlargedCentral v G`
  with the action of `N(k)` through its action on `A(S)` and on `V(A_G)` (KP §4.3.4).
- `B.enlargedTranslatedApartmentMap g x = g · (apartmentMap x.1, x.2)`, the point of the enlarged
  apartment `g · Ã(S)` of the maximal split torus `g S g⁻¹`.
- `B.enlargedStabilizer x` is the full stabilizer of a point of the enlarged building.
- `B.enlargedTranslation : V(S) → TranslationSpace B.i × EnlargedCentral v G` is the map through
  which `V(S)` translates the enlarged apartment (KP §4.3.4): the quotient map to the translation
  space of `A(S)`, and `v ↦ (χ ↦ ⟨χ|_S, v⟩)` (`BruhatTits.Cartan.restrictionEvaluation`). As over
  a local field (`Langlands.Geometry.Building.Admissible.Maps`), an element `z` of the
  centralizer of `S` acts on `A(S)` by `ν(z)` with `⟨χ, ν(z)⟩ = -ord_v(χ(z))`
  (`IntegerValuationBuildingData.translation`, `IntegerCentralizer`), so `z` acts on the enlarged
  apartment by `enlargedTranslation ν(z)`.

## Scope

No metric, no comparison with the reduced building beyond the product structure, and no
relation between enlarged buildings over different fields is asserted.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §4.3 before Definition
4.3.2, Definition 4.3.2, Lemma 4.3.3 and §4.3.4 (printed pp.178–179 / PDF pp.209–210); (2.6.3)
and §2.6(d) for the valuation homomorphism. The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, PDF p.25, fix the positive
convention for the valuation homomorphism; they list no change to §4.3.
