# Central translates of admissible maps

This module states `Langlands.Geometry.Building.AdmissibleCentralTranslateStatement`. It
states the result and does not prove it.

## Statement

For a nonarchimedean local field `F`, affine group schemes `G`, `H` with arbitrary supplied
building data `B`, `B'`, a homomorphism `f : G ⟶ H` and an `f`-admissible map
`Φ : B̃(G) → B̃(H)` of enlarged buildings, the map `z ↦ Φ(z) + w` is `f`-admissible for every
`w ∈ V(A_H) = CentralFactor H`, where `+ w` is `B'.centralTranslate w`, translation in the
central factor of `B̃(H) = B(H) × V(A_H)`.

## Relation to the source

KP Lemma 14.0.5 (printed p.491, `f` an isomorphism) and KP Proposition 14.1.1 (printed p.493,
`f` a faithfully flat quotient map satisfying the lift condition imposed on printed p.492, which
the proof of 14.1.1 uses to describe the kernel of the lifted map `G_sc → H_sc`) describe all
admissible maps of enlarged buildings in those two cases as the translates by `V(A_H)` of one of
them. The present statement is the direction of that description that holds for every
homomorphism `f`, with no lift condition: a translate by `V(A_H)` of an admissible map is
admissible. It is derived from Definition 14.0.1 and the product structure of the enlarged
building, not from those two results: `centralTranslate` commutes with the action of `H(F)`
(`centralTranslate_smul` in the Library), and on an enlarged apartment `h · Ã(S')` it is
translation by `(0, w)`, which commutes with the translation action of `V(S')`; so the chart map
`a` of `Φ` can be replaced by `(0, w) + a`. It is the elementary source of the non-uniqueness of
admissible maps of enlarged buildings, which KP stress after Fact 14.0.2 ("in general there can
be many such maps").

Translation by `V(A_H)` is not the only source of non-uniqueness. For the inclusion of the
diagonal split torus `T` in `SL₂`, `V(A_H)` is zero, yet the choice of the image of a fixed point
of `B̃(T)` in the apartment of `T` gives distinct admissible embeddings (KP Example 14.0.3 and
Proposition 14.6.2).

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1, Fact 14.0.2 and the paragraph after it, Lemma 14.0.5 and
Example 14.0.3 (printed pp.490–492 / PDF pp.521–523), the lift condition (printed p.492),
Proposition 14.1.1 (printed p.493), Proposition 14.6.2 (printed p.503).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
