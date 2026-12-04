# Descent of admissible embeddings from the maximal unramified extension

This module proves `AdmissibleEmbeddingDescentStatement`, Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach*, Corollary 14.7.3, for the buildings of a valid KP building assignment `𝔅` whose
data satisfy unramified descent. Let `F` be a nonarchimedean local field,
`K = inertiaFixedField F` its maximal unramified extension and `Γ = Aut(K/F)`. Let `e : G → H` be
a closed immersion of connected reductive groups over `F`. If for all building data of `G_K` and
`H_K` over `K` there is an `e_K`-admissible map of enlarged buildings (KP Definition 14.0.1),
then there is an `e`-admissible map `B̃(G) → B̃(H)` of the enlarged buildings that `𝔅` assigns.

The final theorem `admissibleEmbeddingDescent` applies `admissibleEmbeddingDescent_of_metric` to
`unramifiedEmbeddingMetric`, the proof of `UnramifiedEmbeddingMetricStatement` (KP Lemma 14.5.6
and the metric assertions of Proposition 14.7.1 over `K`).

In KP, the admissible embeddings over `K` form a complete nonpositively curved space on which
`Γ` acts with bounded orbits (Proposition 14.7.1). A fixed point exists by Corollary 1.1.19
(Corollary 14.7.2), and it restricts to the `Γ`-fixed points, which are the building over `F`
(Corollary 14.7.3). The implemented proof follows this outline with two changes.

- *Fixed point on a slice.* The metric used on `B̃(H_K)` is the product of the invariant root
  distance and a Euclidean norm in chosen linear coordinates on the central factor. These
  coordinates are arbitrary, so the norm need not be invariant under the Galois action on the
  central factor. For example, the two coordinate axes of the dual of the character lattice of
  the restriction of scalars of `𝔾_m` from an unramified quadratic extension are swapped by
  Galois, and the coordinates may weight them differently. Then the action on the whole space of
  admissible maps need not be isometric, and Corollary 1.1.19 does not apply to it. The proof
  applies Corollary 1.1.19 to a smaller space instead: the admissible maps whose value at a fixed
  `Γ`-invariant source point `x₀` has central coordinate `0`. This subspace is closed, nonempty
  and nonpositively curved, and its distance is the reduced distance of the values at `x₀`. So
  `Γ` acts on it isometrically with bounded orbits (`DescentFixedPoint`).
- *Restriction through a central comparison.* The proof does not identify the `Γ`-fixed points
  of `B̃(G_K)` with `B̃(G)`. A linear map `ext : Hom(X^*_F(G), ℝ) → Hom(X^*_K(G_K), ℝ)`, built
  from norm characters, is `G(F)`-equivariant and has `Γ`-fixed values
  (`DescentCentralComparison`). A point `(x, c)` of `B̃(G)` goes to the `Γ`-fixed point
  `(e_G x, ext c)` of `B̃(G_K)`. The reduced component of its image under the fixed map `θ` is
  `Γ`-fixed, hence of the form `e_H y` for a unique `y ∈ B(H)`. The descended map sends `(x, c)`
  to `(y, centralFactorMap e c)` (`DescentApartment`).

The steps are proved in the modules `DescentGaloisTransport`, `DescentGaloisConjugate`,
`DescentUnramifiedConjugation`, `DescentFixedPoint`, `DescentCentralComparison` and
`DescentApartment`. This module assembles them.

## Two invariance lemmas

- `invariantRootDistance_coefficientConjugation`: the coefficient action of `σ ∈ Γ` on the
  reduced building over `K` built from Galois-stable apartment data
  (`UnramifiedBuildingDescent.coefficientConjugation`) preserves the invariant root distance.
  Two points lie in a common translated apartment `g · a`, `g · c`
  (`MaximalUnramified.commonApartments`). The action sends them to `σ(g) · σ(a)`, `σ(g) · σ(c)`,
  the distance of such points is the root distance of `a` and `c`
  (`invariantRootDistance_smul_apartmentMap`), and the Galois action on the apartment preserves
  root distances (`KPApartmentData.rootDistance_galoisAction`).
- `isAdmissibleEnlargedMap_coefficientConj`: for a homomorphism `f : G → H` over `F`, the
  coefficient conjugate `σ ⋆ θ` of an `f_K`-admissible map `θ` is admissible. This is
  `CoefficientConjugation.isAdmissibleEnlargedMap_conj`. Its chart hypothesis is supplied by
  the Galois transport of chart squares `IsChartSquare.galois` with the transported torus map
  `galoisHomTransport σ φ`, whose real cocharacter map is computed by
  `cocharacterMapReal_galoisHomTransport`.

## Completeness for the evaluation metric

`completeSpace_of_dist_eq_eval`: let `P` be a predicate on maps `X → Y` into a metric space,
`X` nonempty, and `m` a metric on `{f // P f}` whose distance is the distance of the values at
every point. Then `m` defines the uniform structure of pointwise convergence. Each coordinate
pullback of the uniformity of `Y` equals the uniformity of `m`, and the pointwise uniformity is
their infimum. So completeness of the subtype for pointwise convergence gives completeness for
`m`. `UnramifiedEmbeddingMetricStatement` states completeness for pointwise convergence, while
the fixed point theorem uses the metric.

## Descent from one pair of building data

`UnramifiedBuildingDescent.exists_admissible_of_unramifiedData` treats the building data over `K`
built from Galois-stable apartment data of special `F`-tori of `G` and `H`, with the reduced
embeddings `e_G`, `e_H` of unramified descent (UR 1–UR 4, KP §9.5). Given one `e_K`-admissible
map over `K`, it produces an `e`-admissible map over `F`.

1. *Metric on `B̃(H_K)`.* The glued retraction distance of the reduced building
   (`exists_retractionDistance`, `exists_metric_of_retractionDistance`) is a metric, and it equals
   the invariant root distance (`eq_invariantRootDistance_of_invariant`). The central factor
   `Hom(X^*_K(H_K), ℝ)` is finite-dimensional, since the character lattice is free of finite
   rank (`rationalCharacterLattice`). A linear isomorphism `coord` onto `ℝⁿ` with the Euclidean
   norm gives the product metric of KP §4.3.5 on `B̃(H_K)`:
   `dist(x, y) = √(d(x₁, y₁)² + ‖coord x₂ − coord y₂‖²)`.
2. *Metric on admissible maps.* With a split component of `G_K` (`splitComponentStatement`),
   `UnramifiedEmbeddingMetricStatement` gives a complete nonpositively curved metric on the
   `e_K`-admissible maps whose distance is the distance of the values at every source point.
   Completeness is transferred to the metric by `completeSpace_of_dist_eq_eval`.
3. *Fixed point.* The images of `e_G` and `e_H` are fixed by the coefficient action. So the
   source point `x₀ = (e_G(a₀), 0)`, for a point `a₀` of the base apartment of `B(G)`, and the
   reduced target point `y₀ = e_H(b₀)`, for a point `b₀` of the base apartment of `B(H)`, are
   `Γ`-fixed. The hypothesis supplies one `e_K`-admissible map `θ₀`. With the two invariance
   lemmas, `exists_admissible_conj_fixed` (`DescentFixedPoint`) gives an `e_K`-admissible map
   `θ` with `σ ⋆ θ = θ` for all `σ ∈ Γ`. It applies KP Corollary 1.1.19 on the closed subspace
   of admissible maps with central coordinate `0` at `x₀`. That subspace contains the central
   translate of `θ₀` and carries the reduced distance of the values at `x₀`.
4. *Central factors.* The maximal split torus of `𝔅` for `G` has surjective restriction
   evaluation `V(S) → Hom(X^*_F(G), ℝ)`, since the enlarged translation is bijective for a valid
   assignment. `UnramifiedCentral.centralExtension` then gives an equivariant linear map
   `ext : Hom(X^*_F(G), ℝ) → Hom(X^*_K(G_K), ℝ)` with `Γ`-fixed values. It agrees with the base
   change of cocharacters on the enlarged translations of `S`
   (`centralComparison_restrictionEvaluation`).
5. *Restriction.* `exists_descendedMap` turns `θ` into an equivariant map `Φ : B̃(G) → B̃(H)`.
   For `z ∈ B̃(G)` the point `(e_G z₁, ext z₂)` is `Γ`-fixed, so the reduced component of
   `θ(e_G z₁, ext z₂)` is `Γ`-fixed. It lies in the image of `e_H`, which is the set of
   `Γ`-fixed points (UR 1). `(Φ z)₁` is its preimage under the injective map `e_H`, and
   `(Φ z)₂ = centralFactorMap e z₂`. `enlargedApartmentDescent` proves that `Φ` is
   `e`-admissible.

## The corollary

`admissibleEmbeddingDescent_of_metric` derives `AdmissibleEmbeddingDescentStatement` from
`UnramifiedEmbeddingMetricStatement`. Unramified descent for `G` and `H`
(`KPBuildingDatum.SatisfiesUnramifiedDescent`) supplies the special tori, the Galois-stable
apartment data and the embeddings with their comparisons. The hypothesis of the corollary,
applied to the two building data over `K`, supplies the admissible map required by
`exists_admissible_of_unramifiedData`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Corollary 1.1.19, printed
p. 7; §4.3.5; §9.5; Definition 14.0.1, printed p. 490 (PDF p. 521); Lemma 14.5.6, printed
pp. 501–502 (PDF pp. 532–533); Proposition 14.7.1 and Corollaries 14.7.2 and 14.7.3, printed
pp. 504–505 (PDF pp. 535–536).
