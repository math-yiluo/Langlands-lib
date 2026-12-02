# Adapted pairs from closest points (KP Lemma 14.8.3)

This module states `Langlands.Geometry.Building.ClosestPointAdaptedStatement`: over the maximal
unramified extension `K` of a nonarchimedean local field, an adapted pair for the groups over a
finite Galois extension `ℓ/K` that splits them gives an adapted pair over `K`, by taking the
point of `B(H)` closest to the given point of `B(H_ℓ)`. It states the result and does not prove
it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. Let `f : G → H` be
a closed immersion of `K`-group schemes with building data
`B : MaximalUnramified.BuildingData F G` and `B' : MaximalUnramified.BuildingData F H`
(maximal split tori `S`, `S'`), and `aG : A → G` the split component `A_G` of `G`. Let
`t : T → G` and `t' : T' → H` be maximal tori (`IsMaximalTorus`) with `s : S → T` and
`s' : S' → T'`.

Let `ℓ/K` be a finite Galois extension, `vℓ` a surjective integer-valued valuation of `ℓ` and
`e` a natural number with `vℓ(a) = v(a)^e` for `a ∈ K`. Since `K` is Henselian, being algebraic
over the complete field `F`, `vℓ` is then the normalization of the unique extension of `v` and
`e` is the ramification index, which is the setting of KP §7.9. Assume that the base changes `t_ℓ : T_ℓ → G_ℓ` and
`t'_ℓ : T'_ℓ → H_ℓ` are maximal split tori (`IsMaximalSplitTorus`), with apartment classes
`D_G`, `D_H` for the order function of `vℓ`, and let `θ_G : B(G) → D_G.ReducedBuilding` and
`θ_H : B(H) → D_H.ReducedBuilding` be maps with `IsGaloisScalarExtension ℓ vℓ t B s D_G e θ_G`
and `IsGaloisScalarExtension ℓ vℓ t' B' s' D_H e θ_H` (the KP 7.9.2 embeddings, see
`Langlands/Geometry/Building/Admissible/ScalarExtension.md`).

Let `B_ℓ` and `B'_ℓ` be the building data of `G_ℓ` and `H_ℓ` over `vℓ` built from the split
maximal tori `t_ℓ`, `t'_ℓ`, the apartment classes `D_G`, `D_H`, any centralizer data `C_G`,
`C_H` and the proofs of connected reductivity and of `ω`-compatibility (so that
`B_ℓ.ReducedBuilding` is `D_G.ReducedBuilding` and `B'_ℓ.ReducedBuilding` is
`D_H.ReducedBuilding`). Let `f_ℓ : G_ℓ → H_ℓ` be the base change of `f` and `aGℓ` the split
component of `G_ℓ`. Give `B(H_ℓ) = D_H.ReducedBuilding` a metric that is complete,
non-positively curved (`Langlands.Geometry.Metric.KP.IsNonpositivelyCurved`, KP Definition
1.1.8), invariant under `H_ℓ(ℓ)` (`IsIsometricSMul`), and whose restriction to every apartment
`h · A(T'_ℓ)` is the root distance (`KPApartmentData.IsRootDistanceMetric`).

Let `x ∈ B(G)` and `y₁ ∈ B(H_ℓ)` be such that

- `x` is special (`B.apartment.IsSpecialBuildingPoint x`), and
- for some central parts `c`, `c'` the pair `((θ_G x, c), (y₁, c'))` is adapted for `G_ℓ` and
  `H_ℓ` (`IsAdaptedPair B_ℓ B'_ℓ f_ℓ aGℓ (θ_G x, c) (y₁, c')`).

Then

1. there is exactly one `y ∈ B(H)` with `dist (θ_H y) y₁ ≤ dist (θ_H y') y₁` for all
   `y' ∈ B(H)`, the point of `B(H)` closest to `y₁`;
2. for that `y` and all central parts `c ∈ V(A_G)`, `c' ∈ V(A_H)`, the pair `((x, c), (y, c'))`
   is adapted for `G` and `H` (`IsAdaptedPair B B' f aG (x, c) (y, c')`).

## Relation to the source

KP Lemma 14.8.3 (printed pp.507–508) works over a strictly Henselian field `k` with a discrete
valuation; here `k = K`. It assumes that `ℓ/k` is a finite Galois extension splitting `G` and
`H`, that `x̃ ∈ B̃(G)` is absolutely special, and that `(x̃, ỹ₁)` is a pair of adapted points for
`G_ℓ` and `H_ℓ`, and concludes that `(x̃, ỹ)` is a pair of adapted points for `G` and `H`, where
`ỹ ∈ B̃(H)` is the point closest to `ỹ₁` (unique by KP Proposition 1.1.20, `B̃(H)` being a closed
convex subset of `B̃(H_ℓ)`). The statement replaces KP's hypothesis that `x̃` is absolutely
special by a weaker one; the section "The specialness hypothesis" below explains this. It also
differs from the source as follows.

- **Splitting.** Over `K` every connected reductive group is quasi-split (Steinberg's theorem,
  KP Theorem 2.3.3(2)), so the maximal torus `T ⊇ S` is the centralizer `Z_G(S)`, and it splits
  over `ℓ` exactly when `G` does (its Galois action on characters is the `*`-action on the based
  root datum). So "`ℓ` splits `T` and `T'`" is KP's hypothesis that `ℓ` splits `G` and `H`, in
  the form the 7.9.2 embeddings of `ScalarExtension` need.
- **Reduced closest point and central parts.** By Definition 14.5.1, `(x̃, ỹ)` is adapted
  exactly when the reduced part of `ỹ` lies in `B(H)_{A_G}` and `(x, y_M)` is adapted, so
  adaptedness depends only on the reduced parts of `x̃` and `ỹ`. The embedding
  `B̃(H) = B(H) × V(A_H) → B̃(H_ℓ) = B(H_ℓ) × V(A_{H_ℓ})` is a product of `θ_H` and a linear map,
  and the metric is a product metric, so the reduced part of the closest point `ỹ` is the point
  `y` of `B(H)` closest to `y₁`. The statement therefore uses the reduced closest point and
  allows any central parts, in the hypothesis (`∃ c c'`) and in the conclusion (`∀ c c'`); this
  avoids fixing the normalization of `V(A_H) → V(A_{H_ℓ})`.
- **Metric.** KP's metric on the enlarged building `B̃(H_ℓ) = B(H_ℓ) × V(A_{H_ℓ})` combines a
  metric on the reduced building `B(H_ℓ)`, coming from a compatible system of Weyl-invariant
  Euclidean metrics on the reduced apartments (KP §1.1, §4.2), with an independent Euclidean
  metric on `V(A_{H_ℓ})` (KP §4.3.5). The statement concerns the reduced factor only. For it, it
  takes the root distance `KPApartmentData.rootDistance` (the square root of the sum of
  `a(x - y)²` over the roots `a`), which is invariant under the Weyl group and under
  `Gal(ℓ/K)`, and quantifies over the metrics on `B(H_ℓ)` that restrict to it on every
  apartment. Any two points of the building lie in a common apartment, so there is at most one
  such metric; KP §4.2 shows that it is complete, non-positively curved and
  `H_ℓ(ℓ)`-invariant. The closest point does not change when the
  metric is multiplied by a constant, so the normalization `vℓ` of the valuation of `ℓ` does not
  affect it.
- **Uniqueness of the closest point** is part of the conclusion (KP Proposition 1.1.20 and the
  sentence before Lemma 14.8.3).

Adaptedness over `ℓ` is with respect to the split component `A_{G_ℓ}` of `G_ℓ`, as in KP, which
may be larger than the base change of `A_G`.

The authors' corrections of 1 November 2024 revise the existence and continuity arguments
for Proposition 1.1.20 (PDF pp. 1–3) and add `G(k)`-invariance to Proposition 4.2.1
(PDF pp. 28–29). The Library proves Proposition 1.1.20 as
`Langlands.Geometry.Metric.KP.nearestPointProjection` using the squared-distance midpoint
inequality. The text of Lemma 14.8.3 is unchanged in the corrections.

## The specialness hypothesis

- **How it differs from the source.** KP Lemma 14.8.3 assumes that `x̃` is absolutely special.
  By KP Definition 7.11.1(2), this means that `x̃` is special over every finite separable
  extension `ℓ'/k`, with `B(G)` viewed in `B(G_{ℓ'})` through the embedding of §7.9.2. The
  statement assumes only that the reduced part `x` of `x̃` is special in `B(G)`
  (`B.apartment.IsSpecialBuildingPoint x`). This is the case `ℓ' = k` of KP's hypothesis, and it
  is the only specialness that KP's proof uses, through Lemma 14.5.4.
- **Why the statement implies the source form.** An absolutely special point is special over
  `k`, so it satisfies the hypothesis of the statement. The other hypotheses and the conclusion
  correspond to KP's as described in "Relation to the source". So the lemma with KP's
  hypothesis follows from the statement by weakening the hypothesis.
- **The embedding of §7.9.2.** The statement uses KP's embeddings `B(G) → B(G_ℓ)` and
  `B(H) → B(H_ℓ)` of §7.9.2 only for the given finite Galois extension `ℓ/K` that splits `T` and
  `T'`, in the form `IsGaloisScalarExtension`. Absolute specialness involves the embedding for
  every finite separable extension, including non-Galois ones, which KP construct from the
  Chevalley valuation of a quasi-split pinning. This module neither uses nor defines that
  embedding or absolute specialness.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Lemma 14.8.3 and the
paragraph before it (printed pp.507–508 / PDF pp.538–539), Definition 14.5.1 and Lemma 14.5.4
(printed pp.500–501), Proposition 1.1.20, Definition 1.1.8, §4.2, §4.3.5 (printed
pp.179–180), §7.9.2, Definition 7.11.1,
Theorem 2.3.3(2). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
