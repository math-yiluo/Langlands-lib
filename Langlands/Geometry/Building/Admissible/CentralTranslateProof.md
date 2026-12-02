# Proof that central translates of admissible maps are admissible

Module `Langlands.Geometry.Building.Admissible.CentralTranslateProof`.

`Langlands.Geometry.Building.admissibleCentralTranslate : AdmissibleCentralTranslateStatement.{u}`
proves the statement `Langlands.Geometry.Building.AdmissibleCentralTranslateStatement` of
`Langlands/Geometry/Building/Admissible/CentralTranslateStatement.lean` at arbitrary universe
`u`, with no hypothesis beyond those of the statement.

## Statement proved

For a nonarchimedean local field `F`, affine group schemes `G`, `H` over `F` with supplied
building data `B`, `B'`, a homomorphism `f : G ⟶ H` and an `f`-admissible map
`Φ : B̃(G) → B̃(H)` of enlarged buildings (`IsAdmissibleEnlargedMap B B' f Φ`, KP Definition
14.0.1), the map `B'.centralTranslate w ∘ Φ` is `f`-admissible for every
`w : CentralFactor H`. Here `B'.centralTranslate w (y, c) = (y, c + w)` on
`B̃(H) = B(H) × CentralFactor H`.

## Proof

The module proves two lemmas in the namespace
`Langlands.Geometry.Building.ValuationBuildingData` and derives the statement from the second.

- `centralTranslate_enlargedTranslatedApartmentMap`: for `g : G(F)` and a chart coordinate
  `x = (p, c)` of the enlarged apartment `Ã(S) = A(S) × CentralFactor G`,
  `B.centralTranslate w (B.enlargedTranslatedApartmentMap g x) =
  B.enlargedTranslatedApartmentMap g (p, c + w)`. The translated chart map is
  `x ↦ g • B.enlargedApartmentMap x`; `centralTranslate_smul` of
  `Langlands.Geometry.Building.KPEnlargedBuilding` moves `centralTranslate w` past `g`, and
  `B.centralTranslate w (B.enlargedApartmentMap (p, c)) = B.enlargedApartmentMap (p, c + w)`
  holds by definition.

- `IsAdmissibleEnlargedMap.centralTranslate`: if `Φ` is `f`-admissible, so is
  `B'.centralTranslate w ∘ Φ`. The two fields of `IsAdmissibleEnlargedMap` are checked as
  follows.
  1. Equivariance (`map_smul`): `B'.centralTranslate w (Φ (g • y)) =
     B'.centralTranslate w (f(g) • Φ y) = f(g) • B'.centralTranslate w (Φ y)`, by the
     equivariance of `Φ` and `centralTranslate_smul`.
  2. Apartments (`apartment`): for `g : G(F)`, the admissibility of `Φ` gives `h : H(F)`, a
     torus map `φ : S ⟶ S'` with `IsChartTorusMap B B' f g h φ`, and a chart map
     `a : Ã(S) → Ã(S')` with `Φ (B.enlargedTranslatedApartmentMap g x) =
     B'.enlargedTranslatedApartmentMap h (a x)` and `a (B.enlargedTranslation v +ᵥ x) =
     B'.enlargedTranslation (cocharacterMapReal φ v) +ᵥ a x`. The same `h` and `φ` are kept,
     and `a` is replaced by `a' x = ((a x).1, (a x).2 + w)`, the translate of `a x` by
     `(0, w)`. The apartment condition for `a'` is the first lemma applied to `a x`. The
     equivariance of `a'` holds because the action of `TranslationSpace × CentralFactor H` on
     `Ã(S') = A(S') × CentralFactor H` is componentwise: the first components of both sides
     agree by definition, and the second components are `(t + c) + w` and `t + (c + w)`,
     equal by associativity of addition in `CentralFactor H`.

The theorem `admissibleCentralTranslate` introduces the data of the statement and applies
`IsAdmissibleEnlargedMap.centralTranslate`.

## Relation to the source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition 14.0.1 (printed p.490,
PDF p.521) defines `f`-admissible maps. The statement is the direction, valid for every
homomorphism `f`, of the descriptions of all admissible maps of enlarged buildings as the
translates by `V(A_H)` of one of them in Lemma 14.0.5 (printed p.491, PDF p.522, for `f` an
isomorphism) and Proposition 14.1.1 (printed p.493, PDF p.524). KP do not spell out this
direction; the proof above checks the two conditions of Definition 14.0.1 directly.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 and
Lemma 14.0.5 (printed pp.490–491 / PDF pp.521–522), Proposition 14.1.1 (printed p.493 / PDF
p.524). The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
