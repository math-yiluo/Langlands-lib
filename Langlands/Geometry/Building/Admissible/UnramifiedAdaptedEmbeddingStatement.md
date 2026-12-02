# Admissible embeddings through adapted pairs over the maximal unramified field

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its
maximal unramified extension, and `f : G → H` a closed immersion of
connected reductive groups over `K`. The input is building data `B`, `B'`
for `G`, `H` over `K`, with the valuation `MaximalUnramified.valuation F`,
and the split component `aG : A_G → G`. Both groups and their maximal
split tori, apartments and actions come from the supplied data.

`UnramifiedAdaptedEmbeddingStatement` states the enlarged-building
correspondence:

- Every `IntegerValuationBuildingData.IsAdmissibleEnlargedMap B B' f θ`
  is injective and every graph point `(x̃, θ(x̃))` is adapted.
- Each `IntegerValuationBuildingData.IsAdaptedPair B B' f aG x̃ ỹ`
  determines a unique admissible map taking `x̃` to `ỹ`.

Injectivity is the consequence of KP Lemma 14.2.1 for closed
immersions. The first clause uses Proposition 14.6.2(2), which identifies
the graph points with adapted pairs in the enlarged formulation of
Remark 14.5.2. The second clause is the existence and uniqueness on the
enlarged buildings in Proposition 14.6.1. On a chart containing `x̃`,
the translation formula in the definition of admissibility gives the
map by translating `ỹ` via the torus inclusion. The Lean proposition
retains the enlarged correspondence used in Proposition 14.7.1, where
evaluation at `x̃` identifies the space of embeddings with the set of
adapted `ỹ`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Propositions 14.6.1 and 14.6.2(2), printed pp. 502–504 (PDF pp. 533–535).
Definition 14.5.1 and Remark 14.5.2, printed p. 500 (PDF p. 531).
Lemma 14.2.1, printed p. 495 (PDF p. 526), gives injectivity.
Proposition 14.7.1, printed pp. 504–505 (PDF pp. 535–536), uses the
evaluation correspondence over the extension field. The corrections of
1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave the Chapter 14 statements unchanged.
