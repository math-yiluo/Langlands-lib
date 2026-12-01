# Admissible maps for isomorphisms (KP Lemma 14.0.5)

This module states `Langlands.Geometry.Building.AdmissibleIsomorphismStatement`, KP Lemma 14.0.5,
for the buildings of a valid KP building assignment. It states the result and does not prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid`, `F` a nonarchimedean local field (any
universe `u`, any characteristic), `G` and `H` connected reductive groups over `F` with the
assignment's building data `B = 𝔅.buildingData F G hG` and `B' = 𝔅.buildingData F H hH`, and
`f : G ⟶ H` an isomorphism (`IsIso f`). Then there is a map `Φ : B(G) → B(H)` of reduced
buildings such that

1. `Φ` is `f`-admissible (`IsAdmissibleMap B B' f Φ`, KP Definition 14.0.1);
2. every `f`-admissible map `B(G) → B(H)` equals `Φ`;
3. `Φ` is bijective;
4. `(x, c) ↦ (Φ x, f_* c)` is an `f`-admissible map of enlarged buildings
   (`IsAdmissibleEnlargedMap`), where `f_* = centralFactorMap f : V(A_G) → V(A_H)`;
5. every `f`-admissible map `Φ' : B̃(G) → B̃(H)` has the form `z ↦ (Φ z.1, f_* z.2) + w` for some
   `w ∈ V(A_H) = CentralFactor H`, the translation being `centralTranslate w`.

## Relation to the source

KP Lemma 14.0.5 (printed p.491): "If `f` is an isomorphism then there exists a unique
`f`-admissible map `B(G) → B(H)`, namely the map induced by transport of structure. Its product
with the isomorphism `V(A_G) → V(A_H)` induced by `f` is an `f`-admissible map
`B̃(G) → B̃(H)`, and any other such is a translate by `V(A_H)`." Items 1, 2, 4 and 5 are these
assertions. Item 3 records that the unique map is an isomorphism of buildings, which the proof
shows ("Therefore `ϕ` is an isomorphism of buildings"); the identification with transport of
structure is not stated, since the Library has no separate transport-of-structure map for an
abstract isomorphism `f`. The map `f_*` is the source's isomorphism `V(A_G) → V(A_H)`: in the
coordinates `CentralFactor G = Hom(X^*_F(G), ℝ)` the map induced by `f` is precomposition with
`χ ↦ χ ∘ f` (see `Langlands.Geometry.Building.Admissible.Maps`).

The statement concerns the buildings of one assignment: for an isomorphism `f` the data `B` and
`B'` need not be related by any chosen identification, and the existence of an equivariant
isomorphism of buildings is part of the validity axioms (KP Axiom 4.1.17,
`KPBuildingAssignment.HasIsomorphismCompatibility`, applied with the identity of `F`). The proof
in the source then uses that an `f`-admissible map is affine on each apartment with bijective
derivative, and Corollary 4.2.21 (the only `G(k)`-equivariant self-isometry of `B(G)` is the
identity) for uniqueness.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 and
Lemma 14.0.5 with its proof (printed pp.490–492 / PDF pp.521–523); Corollary 4.2.21 (printed
p.175); Axiom 4.1.17. The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
