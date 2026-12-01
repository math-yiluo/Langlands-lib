# Admissible maps for quotient maps (KP Proposition 14.1.1)

This module states `Langlands.Geometry.Building.AdmissibleQuotientStatement`, KP Proposition
14.1.1, for the buildings of a valid KP building assignment. It states the result and does not
prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid`, `F` a nonarchimedean local field, `G` and
`H` connected reductive groups over `F` with the assignment's building data `B` and `B'`, and
`f : G ⟶ H` a quotient map (`IsQuotientHom f`: flat and surjective) satisfying the lift condition
of KP p.492 (`SatisfiesLiftCondition f`, from `Langlands.Geometry.Building.Admissible.LiftCondition`).
Then there is a map `Φ : B(G) → B(H)` such that

1. `Φ` is `f`-admissible;
2. every `f`-admissible map `B(G) → B(H)` equals `Φ`;
3. `Φ` is surjective;
4. `(x, c) ↦ (Φ x, f_* c)` is an `f`-admissible map `B̃(G) → B̃(H)`, with
   `f_* = centralFactorMap f`;
5. every `f`-admissible map `Φ' : B̃(G) → B̃(H)` is `z ↦ (Φ z.1, f_* z.2) + w` for some
   `w ∈ V(A_H)` (`centralTranslate w`).

## Relation to the source

KP Proposition 14.1.1 (printed p.493): for a quotient map `f : G → H`, "There exists a unique
`f`-admissible map `B(G) → B(H)`. It is surjective. Its product with the map `V(A_G) → V(A_H)`
induced by `f` is an `f`-admissible map `B̃(G) → B̃(H)` and any other such is a translate of this
by `V(A_H)`." The five items are these assertions.

The source imposes the lift condition on all homomorphisms of Chapter 14 (printed p.492, "We
impose the following condition on the homomorphism `f`"), and the proof of Proposition 14.1.1 uses
it ("By our assumption on `f` this kernel is a product of some of the simple factors of
`G_sc`"). The statement therefore assumes it. A quotient map in the source is a faithfully flat
homomorphism, which is `IsQuotientHom`.

The map of central factors: the proof describes it as the map `V(Z(G)°) → V(Z(H)°)` induced by
`Z(G)° → Z(H)°`, translated to the map `V(G/G_der) → V(H/H_der)` induced by `f`. In the
coordinates `CentralFactor G = Hom(X^*_F(G), ℝ)`, which is `V(G/G_der)` (KP §4.3), this is
precomposition with `χ ↦ χ ∘ f`, the Library's `centralFactorMap f`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: the lift condition (printed
p.492 / PDF p.523), Proposition 14.1.1 and its proof, Lemma 14.1.2 (printed pp.493–494 / PDF
pp.524–525), Lemmas 14.0.4 and 14.0.5 (printed pp.491–492), §4.3 before Definition 4.3.2
(printed p.178). The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
