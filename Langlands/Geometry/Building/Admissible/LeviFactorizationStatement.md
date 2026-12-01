# Factorization of admissible embeddings through `M = Z_H(A_G)` (KP Proposition 14.3.1)

This module states `Langlands.Geometry.Building.AdmissibleLeviFactorizationStatement`, KP
Proposition 14.3.1, for the buildings of a valid KP building assignment. It states the result and
does not prove it.

## The setting

The hypotheses describe the setting of KP §14.3 (first paragraph), which §§14.4–14.6 keep:

- `𝔅` is a KP building assignment with `𝔅.IsValid`; `F` is a nonarchimedean local field (any
  universe `u`, any characteristic);
- `e : G ⟶ H` is a closed immersion (`IsClosedSubgroup e`) of connected reductive groups;
- `a_G : A ⟶ G` is the split component `A_G` of `G`, the maximal split central torus
  (`IsSplitComponent a_G`);
- `m : M ⟶ H` represents the centralizer `Z_H(A_G)` of the torus `a_G ≫ e`
  (`(torusCentralizer (a_G ≫ e)).IsRepresentedBy m`: a monomorphism whose points are the points
  of the centralizer), and `M` is connected reductive (`hM`); KP: "`M = Z_H(A_G)` is a Levi
  subgroup of `H` that contains `G`". The hypothesis `hM` is needed to form the assignment's
  data for `M`; it is a property of `M` that the source establishes, not an extra assumption;
- `e_M : G ⟶ M` satisfies `e_M ≫ m = e`; it is the inclusion `G ⊆ M`.

The building data are `B_G = 𝔅.buildingData F G hG`, `B_H = 𝔅.buildingData F H hH` and
`B_M = 𝔅.buildingData F M hM`, and `e_M* = centralFactorMap e_M : V(A_G) → V(A_M)` is the map
induced by the inclusion `A_G ⊆ A_M` in the coordinates `CentralFactor G = Hom(X^*_F(G), ℝ)`
(see `Langlands.Geometry.Building.Admissible.Maps`).

## Statement

1. For every `e_M`-admissible map `ϕ : B(G) → B(M)` of reduced buildings and every
   `m`-admissible map `ψ : B̃(M) → B̃(H)` of enlarged buildings, the map
   `(x, c) ↦ ψ(ϕ x, e_M* c)` is an `e`-admissible map `B̃(G) → B̃(H)`.
2. Every `e`-admissible map `θ : B̃(G) → B̃(H)` equals `(x, c) ↦ ψ(ϕ x, e_M* c)` for exactly one
   pair `(ϕ, ψ)` as in 1.

## Relation to the source

KP Proposition 14.3.1 (printed p.496): "Let `ϕ : B(G) → B(M)` and `ψ : B̃(M) → B̃(H)` be
admissible embeddings. The composition of `ϕ × ι` with `ψ` is an admissible embedding
`B̃(G) → B̃(H)`. Every admissible embedding `B̃(G) → B̃(H)` arises this way from a unique pair
`(ϕ, ψ)`." Here `ι : A_G → A_M` is the natural inclusion and `ϕ × ι` is
`B̃(G) = B(G) × V(A_G) → B(M) × V(A_M) = B̃(M)`; in the Library coordinates this is
`(x, c) ↦ (ϕ x, e_M* c)`. "Admissible embedding" means admissible map for the inclusion
(KP §14.2; such maps are injective, Lemma 14.2.1), so `ϕ` is `e_M`-admissible, `ψ` is
`m`-admissible and the composite is `e`-admissible. Since `e_M ≫ m = e`, part 1 is an instance
of Fact 14.0.2 together with the admissibility of `ϕ × ι`; part 2 uses Lemma 14.3.2 and the
classification of the admissible embeddings `B̃(M) → B̃(H)` of §9.7.5.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §14.2 and Lemma 14.2.1 (printed p.495), §14.3 with Proposition 14.3.1, Lemma 14.3.2 and
their proofs (printed pp.496–497 / PDF pp.527–528), §9.7.5 (printed pp.371–372 / PDF
pp.402–403).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14 or §9.7.
