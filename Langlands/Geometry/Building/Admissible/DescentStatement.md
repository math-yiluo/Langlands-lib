# Descent of admissible embeddings from the maximal unramified extension (KP Corollary 14.7.3)

This module states
`Langlands.Geometry.Building.AdmissibleEmbeddingDescentStatement`. It states the result and does
not prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid` whose datum for every connected reductive
group over every nonarchimedean local field (in the universe `u`) satisfies unramified descent,
`KPBuildingDatum.SatisfiesUnramifiedDescent`. Let `F` be a nonarchimedean local field,
`K = inertiaFixedField F` its maximal unramified extension, and `e : G ⟶ H` a closed immersion
(`IsClosedSubgroup e`) of connected reductive groups over `F`. Write `G_K`, `H_K` for the base
changes `baseChanged F K G`, `baseChanged F K H` and `e_K` for the base change of `e`.

Assume that for all building data `C_G : MaximalUnramified.BuildingData F G_K` and
`C_H : MaximalUnramified.BuildingData F H_K` there is a map `θ` of enlarged buildings with
`IntegerValuationBuildingData.IsAdmissibleEnlargedMap C_G C_H e_K θ` (KP Definition 14.0.1 over
`K`). Then there is a map `θ : B̃(G) → B̃(H)` of the enlarged buildings that `𝔅` assigns with
`ValuationBuildingData.IsAdmissibleEnlargedMap (𝔅.buildingData F G hG) (𝔅.buildingData F H hH) e θ`.

The module declares a private instance `IsAffineHom (baseChanged k K G).X.hom`, deduced from
`IsAffineHom G.X.hom` because affine morphisms are stable under base change. It adds no
hypothesis.

## Relation to the source

KP Corollary 14.7.3 (printed p. 505) reads: "If there exists an admissible embedding
`B̃(G_K) → B̃(H_K)`, then there exists an admissible embedding `B̃(G) → B̃(H)`." Here `k` is a
Henselian discretely valued field with perfect residue field and `K` its maximal unramified
extension. In the Library `k` is a nonarchimedean local field `F`, and the buildings over `F` are
those of the assignment `𝔅`.

- **Buildings over `K`.** KP speak of the building of `G_K`. The Library supplies building data
  over `K` as structures (`MaximalUnramified.BuildingData`). The hypothesis therefore asks for an
  admissible map for every choice of building data of `G_K` and `H_K`, not only for one. By KP
  Proposition 6.2.6, valuations of root datums compatible with `ω` are unique up to equipollence,
  so these data describe the same buildings over `K`. In the intended application the hypothesis
  comes from Proposition 14.8.4 and Proposition 14.6.1 over `K`, which hold for all building data.
  Proposition 14.8.4 supplies an adapted pair, and Proposition 14.6.1 turns it into an admissible
  embedding. The Library states these over `K` as
  `HenselianAdaptedExistenceStatement` and `UnramifiedAdaptedEmbeddingStatement`.
- **Galois descent of buildings.** `KPBuildingDatum.SatisfiesUnramifiedDescent` supplies
  the reduced fixed-locus comparison of KP §9.5. It gives building data `C` over `K` with
  a coefficient action of `Γ = Gal(K/F)` on `C.ReducedBuilding` and an injective
  `G(F)`-equivariant map onto its fixed locus, with the apartment comparisons UR 2–UR 3.
  The enlarged comparison takes its product with the comparison of central factors
  from KP §§9.1–9.2.1. In the Library coordinates these factors are `Hom(X^*_F(G), ℝ)`
  (`CentralFactor`) and `Hom(X^*_K(G_K), ℝ)` (`IntegerValuationBuildingData.EnlargedCentral`).
  Base change identifies `X^*_F(G)` with the invariant character lattice in `X^*_K(G_K)`.
  Restriction identifies invariant real-valued functionals on the upper lattice with
  all real-valued functionals on this sublattice. Its inverse extends a functional
  linearly to the real span of the invariant lattice and precomposes with averaging
  over the finite quotient of `Γ` acting on the upper lattice. For `g ∈ G(F)`, the
  character-valuation functional of its scalar extension is invariant and restricts
  to the character-valuation functional of `g`. Here the ramification index is `1`,
  expressed by `MaximalUnramified.order_base_eq_localFieldOrder`. Thus the product
  comparison identifies `B̃(G)` equivariantly with `B̃(G_K)^Γ`.
- **Proof in the source.** KP derive Corollary 14.7.3 from Corollary 14.7.2 with `ℓ = K`.
  Corollary 14.7.2 combines Proposition 14.7.1 with Corollary 1.1.19. Proposition 14.7.1 says
  that the set of admissible embeddings over `K`, with the evaluation metric, is a complete metric
  space of nonpositive curvature on which `Γ` acts with finite orbits. The coefficient action
  is isometric for an invariant reduced metric and a central Euclidean metric averaged
  over the finite action on the central factor. Conjugation by the coefficient actions
  preserves admissibility since these actions are semilinear on rational points and
  transport the apartment maps with their cocharacter directions. Corollary 1.1.19
  says that a group of isometries with bounded action on a nonempty complete nonpositively curved
  metric space fixes a point. A `Γ`-equivariant admissible embedding over `K` maps the
  fixed points of `B̃(G_K)` to those of `B̃(H_K)`. Through the product identifications it
  gives a `G(F)`-equivariant map `B̃(G) → B̃(H)`, since extending rational points to `K`
  commutes with the inclusion.

To check the apartment clause of Definition 14.0.1(2), choose a maximal `F`-split torus
`S ⊆ G` and a special `F`-torus `T ⊇ S` by UR 2. UR 3 puts `Ã(S, G)` inside
`Ã(T_K, G_K)` through the reduced and central comparisons. The admissible map over `K`
takes that apartment into the apartment of a maximal `K`-split torus of `H_K` containing
`e_K(T_K)`. Choose a point of `Ã(S, G)`. The maximal bounded subgroup of `S(K)` fixes
its image in `Ã(T_K, G_K)` because the split-torus action there is by character
valuations. By `e_K`-equivariance the reduced image point in `B(H_K)` is fixed by the
maximal bounded subgroup of `e(S)(K)`. It is also `Γ`-fixed.

Apply KP Proposition 9.3.11(1) to that point twice, for the split subtorus `e(S)` of `H`.
The resulting special `F`-torus `T'` of `H` contains `e(S)` and its upper apartment
contains the reduced image point. The maximal `F`-split subtorus `S'` of `T'` therefore
contains `e(S)`. UR 3 identifies the fixed part of the apartment of `T'_K` with the
descended apartment of `S'`, using the comparison from UR 2 for that chart.

The two upper target apartments may be different, but both contain the image point
and their tori both contain `e(S)_K`. Their real translations in the directions of
`e(S)` agree at that point. Indeed, the valuation image of `e(S)(F)` is a full lattice
in `V(e(S))` and its vectors translate the point by the same rational-point action in
both enlarged apartments. The straight segments from the point to those lattice
translates agree by uniqueness of geodesics. Subdivision gives agreement on rational
directions and continuity gives agreement on all of `V(e(S))`. This is the
lattice-translation argument in the corrections to KP §9.3, applied in the enlarged
product with its Euclidean central factor. The full image of `Ã(S, G)` is thus in the
apartment of `T'_K` and fixed by `Γ`. In the descended chart of `S'`, UR 3 on the
reduced factor and restriction of functionals on the central factor give the
translation law induced by `S → S'`. Both comparisons use ramification index `1`.

No tameness, splitting or residue-characteristic hypothesis is made. The Library theorem
`bruhatTitsCompletionCertificate` provides a valid assignment all of whose data satisfy
unramified descent, so the hypotheses on `𝔅` can be met.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.7.1 and
Corollaries 14.7.2 and 14.7.3, printed pp. 504–505 (PDF pp. 535–536), Definition 14.0.1, printed
p. 490 (PDF p. 521), §§9.1–9.2.1, printed pp. 324–326 (PDF pp. 355–357), Proposition 9.3.11(1),
printed p. 337 (PDF p. 368), §9.5, Proposition 6.2.6, and Corollary 1.1.19, printed p. 7. The
corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, revise the proof
references for Proposition 9.3.11(1) and give the common-translation argument before
Proposition 9.3.13 (PDF pp. 39–40, §9.3).
