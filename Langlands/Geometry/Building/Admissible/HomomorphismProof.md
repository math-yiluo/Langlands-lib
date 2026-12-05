# Admissible maps for homomorphisms satisfying the lift condition: proof

This module proves `Langlands.Geometry.Building.AdmissibleHomomorphismStatement`
(`Langlands.Geometry.Building.Admissible.HomomorphismStatement`): for a valid KP building
assignment `𝔅` satisfying unramified descent and a homomorphism `f : G ⟶ H` of connected
reductive groups over a nonarchimedean local field `F` with `SatisfiesLiftCondition f`, there is
an `f`-admissible map `B̃(G) → B̃(H)` of the assignment's enlarged buildings.

## Declarations

* `Langlands.GroupScheme.IsLiftOfImage.quotient`: if `(q, j, dG, πG, dI, πI, f')` are data of
  the lift condition for `f`, so `q ≫ j = f`, then `(q, 𝟙 I, dG, πG, dI, πI, f')` are data of
  the lift condition for the quotient map `q : G ⟶ I` itself. The identity of `I` is a closed
  immersion (`IsClosedSubgroup.of_iso (Iso.refl I)`), and the covers and the lift `f'` are
  unchanged.
* `Langlands.Geometry.Building.admissibleHomomorphism_of_embeddingExistence`: the statement
  follows from `AdmissibleEmbeddingExistenceStatement`, the existence of admissible embeddings
  for closed immersions of connected reductive groups.
* `Langlands.Geometry.Building.admissibleHomomorphism`: the statement, obtained by applying the
  reduction to `admissibleEmbeddingExistence`
  (`Langlands.Geometry.Building.Admissible.ExistenceProof`), the Library proof of
  `AdmissibleEmbeddingExistenceStatement`.

## The proof

Unpack `SatisfiesLiftCondition f` into an image factorization `f = q ≫ j` with `q : G ⟶ I` a
quotient map, `j : I ⟶ H` a closed immersion, simply connected covers of the derived groups of
`G` and `I`, a lift `f'` of `q`, and the condition on the almost simple factors of the cover of
`G`. This condition concerns only `f'`, so by `IsLiftOfImage.quotient` the same data, with the
identity of `I` in place of `j`, show `SatisfiesLiftCondition q`.

The group `I` is connected reductive because it is the base of the simply connected derived
cover recorded in the lift data (`hl.cover_image.isConnectedReductive`), and this gives the
affineness instance of `I` needed to form its building data.

* `admissibleQuotient` (`Langlands.Geometry.Building.Admissible.QuotientProof`, KP
  Proposition 14.1.1) applied to the quotient map `q` gives an admissible map
  `Φ : B(G) → B(I)` of reduced buildings whose product `(x, c) ↦ (Φ x, f_* c)` with the central
  factor map `centralFactorMap q` is a `q`-admissible map `B̃(G) → B̃(I)`. Only this fourth
  clause of the statement is used.
* The existence of admissible embeddings, applied to the closed immersion `j` with the same
  assignment and descent hypothesis, gives a `j`-admissible map `θ : B̃(I) → B̃(H)`.
* `IsAdmissibleEnlargedMap.comp` (`Langlands.Geometry.Building.Admissible.CompositionProof`,
  KP Fact 14.0.2) shows that `θ ∘ (Φ × f_*)` is `(q ≫ j)`-admissible, and `q ≫ j = f` by the
  first field of the lift data.

The descent hypothesis on the assignment is used only through the existence of admissible
embeddings; KP Proposition 14.1.1 needs only the validity of the assignment.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. The proof follows the
argument of Chapter 14: Fact 14.0.2 (printed p.490, PDF p.521); the image `f(G)`, the
factorization of `f` into the quotient map `G → f(G)` and the closed immersion `f(G) → H`, and
the lift condition (printed p.492, PDF p.523); Proposition 14.1.1 for the quotient map (printed
p.493, PDF p.524); Corollary 14.7.3 with §14.8 for the closed immersion (printed pp.505–508,
PDF pp.536–539). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
