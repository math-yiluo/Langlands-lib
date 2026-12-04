# Descent of the apartment formula for enlarged maps

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified
extension, and `φ : G → H` a closed immersion of connected reductive groups over `F`. A KP
building assignment `𝔅` gives the enlarged buildings `B̃(G)`, `B̃(H)` over `F`. Unramified
descent (KP §9.5, UR 1–UR 4) embeds their reduced buildings into those of building data over `K`.
In Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Corollary 14.7.3, a `Γ`-fixed
admissible embedding over `K` restricts to the fixed points. Through these identifications it
gives an admissible embedding over `F`. This module proves the restriction step and the apartment
clause of Definition 14.0.1(2) for the resulting map.

## Auxiliary facts

- `restrictionEvaluation_eq_of_comp_eq`: if `s = φ ≫ j ≫ inn(h)`, evaluating restricted
  characters along `s` at `w` is evaluating along `j` at `φ_* w`. Characters are invariant under
  conjugation (`DominantMultiple.innerIso_hom_comp_character`).
- `ValuationBuildingData.IsChartTorusMap.mul_chart`: if `(g, h, φ)` is a chart-torus square for
  `f`, so is `(k g, f(k) h, φ)`.
- `ValuationBuildingData.latticeSection_smul_enlargedApartmentMap`: the point `c(ϖ)` of the
  maximal split torus, for a cocharacter `c`, translates the enlarged base apartment by
  `(−1) ⊗ c`. The reduced part is the centralizer translation at the uniformizer. The central
  part is the character valuation of `c(ϖ)`
  (`CocharacterUniformizer.rationalCharacterValuation_latticeSection`). The module
  `AdaptedEmbeddingProof` uses the same computation.
- `ValuationBuildingData.isAdmissibleEnlargedMap_of_chartTranslate`: an equivariant map
  `Φ : B̃(G) → B̃(H)` is admissible if, for one chart-torus square `(1, h, φ)` and points
  `x₀`, `y₀`, it maps `x₀ + v` to the chart translate `h · (φ_* v + y₀)` for all `v ∈ V(S)`.
  The enlarged translation map must be bijective. On the chart at `g`, the proof takes `f(g) h`
  with the same torus map and the affine map `x ↦ φ_*(x − x₀) + y₀`.

## The descended map

`exists_descendedMap` starts from an equivariant map `θ : B̃(G_K) → B̃(H_K)` fixed by coefficient
conjugation (`CoefficientConjugation.conj`). The remaining inputs are:

- equivariant reduced embeddings `e_G`, `e_H`, with `e_H` injective and the image of `e_G`
  coefficient-fixed;
- every coefficient-fixed point of the reduced building of `H_K` in the image of `e_H`;
- an equivariant linear map `ext` of central factors with Galois-fixed values.

The conclusion is an equivariant `Φ : B̃(G) → B̃(H)` with `e_H((Φ z)₁) = (θ(e_G z₁, ext z₂))₁` and
`(Φ z)₂ = centralFactorMap φ z₂`. For a coefficient-fixed point `x`, the reduced part of `θ(x)` is
coefficient-fixed, since `θ` commutes with the coefficient actions. Its preimage under `e_H`
defines the reduced component of `Φ`. Equivariance follows from the injectivity of `e_H` and
`rationalExtend_map`, and from `centralFactorMap_smul` on the central factor.

## The apartment clause

`enlargedApartmentDescent` proves that such a `Φ` is `φ`-admissible
(`ValuationBuildingData.IsAdmissibleEnlargedMap`) when `θ` is admissible for `φ_K`. The building
data over `K` carry the apartment comparisons `HasUnramifiedApartmentComparison` (UR 2–UR 3). The
target also carries the model comparison `HasUnramifiedModelComparison` (UR 4). The map `ext`
must agree with the base change of cocharacters on the enlarged translations of the maximal split
torus `S` of `G`. The proof follows the route described for KP Corollary 14.7.3 in the Markdown
of `DescentStatement`.

1. UR 2–UR 3 for `G` at the identity chart give an `F`-torus `T ⊇ S` with `T_K` maximal
   `K`-split, an upper chart `h_K` of `G_K` with torus `T_K`, and an affine map `a_G`. This map
   identifies the apartment of `S` with part of that upper apartment, with linear part
   `V(S) → V(S_K) → V(T_K)`.
2. The admissible map `θ` gives the target chart `h_H`, the torus map `f_K` and the affine map
   `a_K` on the upper chart `h_K`. Write `x₀ + v` for points of the base enlarged apartment
   over `F`. In the upper coordinates of `G_K` they are `α(v) = Λ(v) + α(0)`, where `Λ` is the
   cocharacter map of step 1. The central coordinate uses the hypothesis on `ext`
   and `restrictionEvaluation_eq_of_comp_eq`. Hence the reduced upper coordinates of the images
   `Φ(x₀ + v)` form an affine map `β` of `v`.
3. The image of `x₀` is fixed by the unramified units of the closed split subtorus
   `φ(S) ⊆ H` (`isFixedByUnramifiedTorusUnits_translatedApartmentMap`). The Library theorem
   `KPBuildingDatum.exists_apartment_of_unitFixed_splitTorus`, applied with the model axioms of
   the valid assignment and UR 4, gives a chart `h` of `B(H)` through that image. Its torus map
   `f` satisfies `S ≫ φ = f ≫ S_H ≫ inn(h)`.
4. Let `E ⊆ V(S)` be the set of `v` with `Φ(x₀ + v)₁ = h · (f_* v + w₀)`. It contains `0`.
   It is stable under the lattice translations `v ↦ v + (−1) ⊗ c`: on both sides these are the
   actions of `φ(c(ϖ))` (`latticeSection_smul_enlargedApartmentMap`,
   `IsChartTorusMap.latticeSection_smul_chartTranslate`). It is convex. To see this, compare the
   two sides in the reduced building of `H_K` through two upper charts. By step 2, `e_H` of the
   left side is `h_H · β(v)`, the image of the affine curve `β` in the upper apartment under the
   chart `h_H` from `θ`. UR 2 for `H` at the chart `h` gives an upper chart `h'_K` and an affine
   map `a_H`. With it, `e_H` of the right side is `h'_K · a_H(q(v))`, for the affine map
   `q(v) = f_*(v) + w₀` into the apartment of `B(H)`. Since `e_H` is injective, `v ∈ E` if and only
   if `(h'_K⁻¹ h_H) · β(v) = a_H(q(v))` in the reduced building of `H_K`: the element
   `h'_K⁻¹ h_H` maps the point `β(v)` of the upper base apartment to the point `a_H(q(v))` of the
   same apartment. The common-segment lemma `KPApartmentData.smul_apartmentMap_lineMap_of_two_eq`
   says that if an element maps two points of the base apartment into the base apartment, then
   it maps their segment to the segment between the images by affine interpolation. Both curves
   are affine in `v`, so the equation holding at `v` and at `w` gives it on the segment between
   them. This is the convexity of `E`. By `mem_of_latticeTranslate_of_segment`, a convex set
   containing `0` and stable under the lattice translations is all of `V(S)`, as in the
   lattice-translation argument of the corrections to KP §9.3.
5. The central component of `Φ` is `centralFactorMap φ`, which matches the chart translate
   (`IsChartTorusMap.enlargedTranslation_snd`). The one-chart criterion then gives
   admissibility. Bijectivity of the enlarged translation comes from the affine structure of the
   valid assignment.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1, printed
p. 490 (PDF p. 521); Corollary 14.7.3, printed p. 505 (PDF p. 536); Proposition 9.3.11(1),
printed p. 337 (PDF p. 368); §9.5. The corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, give the lattice-translation
argument before Proposition 9.3.13 (PDF pp. 39–40, §9.3).
