# Existence of admissible embeddings over a local field: proof

This module proves `Langlands.Geometry.Building.AdmissibleEmbeddingExistenceStatement` as
`Langlands.Geometry.Building.admissibleEmbeddingExistence`. It assembles three Library theorems:

- `Langlands.Geometry.Building.admissibleEmbeddingDescent`, the proof of
  `AdmissibleEmbeddingDescentStatement` (KP Corollary 14.7.3, descent of admissible embeddings
  from `K = inertiaFixedField F` to `F`);
- `Langlands.Geometry.Building.henselianAdaptedExistence`, the proof of
  `HenselianAdaptedExistenceStatement` (KP Proposition 14.8.4, existence of adapted pairs
  over `K`);
- `Langlands.Geometry.Building.unramifiedAdaptedEmbedding`, the proof of
  `UnramifiedAdaptedEmbeddingStatement` (KP Propositions 14.6.1 and 14.6.2(2): every adapted pair
  lies on the graph of exactly one admissible map over `K`).

## Proof

`exists_isAdmissibleEnlargedMap_baseChange_of_henselianAdaptedExistence` supplies the hypothesis
of the descent statement. Let `e : G ⟶ H` be a closed immersion over `F` and let `C_G`, `C_H` be
building data over `K` of the base-changed groups `G_K`, `H_K`.

1. The base change `e_K` is a closed immersion by `IsClosedSubgroup.baseChange`.
2. The building datum `C_G` records that `G_K` is connected reductive, hence smooth, so
   `G_K` is locally of finite type over `K`. It is affine because its structure morphism is
   affine. `exists_isSplitComponent` gives a split component `a_G : A → G_K`, the largest
   central split torus.
3. The existence of adapted pairs gives an adapted pair `(x̃, ỹ)` for `C_G`, `C_H`, `e_K` and
   `a_G`.
4. The second part of `unramifiedAdaptedEmbedding` gives an `e_K`-admissible map
   `θ : B̃(G_K) → B̃(H_K)` with `θ(x̃) = ỹ`.

`admissibleEmbeddingExistence_of_descent_of_henselianAdaptedExistence` applies the descent
statement to this hypothesis. It gives an `e`-admissible map `B̃(G) → B̃(H)` of the enlarged
buildings that the assignment provides. `admissibleEmbeddingExistence_of_descent` instantiates
the hypothesis on adapted pairs with `henselianAdaptedExistence`, and
`admissibleEmbeddingExistence` instantiates the descent hypothesis with
`admissibleEmbeddingDescent`.

The building data of `baseChanged F K G` use the instance `descentStatementAffine`.
Its proof identifies the structure morphism with the pullback of the affine structure morphism of `G`.

## Relation to the source

KP state at the beginning of §14.8 (printed p.505) that Corollary 14.7.3 reduces the existence
of an admissible embedding `B̃(G) → B̃(H)` to the strictly Henselian field `K`. Over `K`,
Propositions 14.6.1 and 14.6.2 identify admissible embeddings with pairs of adapted points, and
Proposition 14.8.4 shows that such pairs exist. This module follows this reduction.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Corollary 14.7.3 and the opening paragraph of §14.8 (printed p.505, PDF p.536);
Propositions 14.6.1 and 14.6.2 (printed pp.502–504, PDF pp.533–535); Proposition 14.8.4
(printed p.508, PDF p.539). The corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
