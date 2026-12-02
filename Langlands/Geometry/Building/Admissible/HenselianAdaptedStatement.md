# Adapted pairs over the maximal unramified extension (KP Proposition 14.8.4)

This module states `Langlands.Geometry.Building.HenselianAdaptedStatement`: over the maximal
unramified extension `K` of a nonarchimedean local field, for connected reductive `K`-groups
`G ⊆ H`, the second sentence of KP Proposition 14.8.4. KP's hypothesis that the point is
absolutely special is replaced by the hypothesis that it is special in `B(G)` and in `B(G_ℓ)`
for the given splitting field `ℓ`. It states the result and does not prove it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. The field `K` is
Henselian, being algebraic over the complete field `F`. Let `f : G → H` be a closed immersion
of `K`-group schemes (`IsClosedSubgroup f`) with building data
`B : MaximalUnramified.BuildingData F G` and `B' : MaximalUnramified.BuildingData F H` (maximal
split tori `S`, `S'`; the building data include connected reductivity of `G` and `H`), and let
`aG : A → G` be the split component `A_G` of `G` (`IsSplitComponent aG`).

Let `t : T → G` and `t' : T' → H` be maximal tori (`IsMaximalTorus`) with `s : S → T` and
`s' : S' → T'`. Let `ℓ/K` be a finite Galois extension, `vℓ` a surjective integer-valued
valuation of `ℓ` and `e` a natural number with `vℓ(a) = v(a)^e` for `a ∈ K`. Since `K` is
Henselian, `vℓ` is then the normalization of the unique extension of `v` and `e` is the
ramification index of `ℓ/K`. This is the setting of KP §7.9. Assume that the base changes
`t_ℓ : T_ℓ → G_ℓ` and `t'_ℓ : T'_ℓ → H_ℓ` are maximal split tori (`IsMaximalSplitTorus`), with
apartment classes `D_G`, `D_H` for the order function of `vℓ`. Let
`θ_G : B(G) → D_G.ReducedBuilding` and `θ_H : B(H) → D_H.ReducedBuilding` be maps with
`IsGaloisScalarExtension ℓ vℓ t B s D_G e θ_G` and `IsGaloisScalarExtension ℓ vℓ t' B' s' D_H e θ_H`.
These are the KP 7.9.2 embeddings, see `Langlands/Geometry/Building/Admissible/ScalarExtension.md`.

Let `B_ℓ` and `B'_ℓ` be the building data of `G_ℓ` and `H_ℓ` over `vℓ` built from the split
maximal tori `t_ℓ`, `t'_ℓ`, the apartment classes `D_G`, `D_H`, any centralizer data `C_G`,
`C_H` and the proofs of connected reductivity and of `ω`-compatibility. So
`B_ℓ.ReducedBuilding` is `D_G.ReducedBuilding` and `B'_ℓ.ReducedBuilding` is
`D_H.ReducedBuilding`. Let `f_ℓ : G_ℓ → H_ℓ` be the base change of `f`. Give
`B(H_ℓ) = D_H.ReducedBuilding` a metric that is complete, non-positively curved
(`Langlands.Geometry.Metric.KP.IsNonpositivelyCurved`, KP Definition 1.1.8), invariant under
`H_ℓ(ℓ)` (`IsIsometricSMul`), and whose restriction to every apartment `h · A(T'_ℓ)` is the root
distance (`KPApartmentData.IsRootDistanceMetric`).

Let `x ∈ B(G)` and `y₁ ∈ B(H_ℓ)` be such that

- `x` is special in `B(G)` (`B.apartment.IsSpecialBuildingPoint x`);
- `θ_G x` is special in `B(G_ℓ)` (`D_G.IsSpecialBuildingPoint (θ_G x)`);
- for some central parts `c`, `c'`, the map `f_ℓ` sends the stabilizer of `(θ_G x, c)` in
  `G_ℓ(ℓ)` into the stabilizer of `(y₁, c')` in `H_ℓ(ℓ)`
  (`B_ℓ.enlargedStabilizer (θ_G x, c) ≤ (B'_ℓ.enlargedStabilizer (y₁, c')).comap f_ℓ`).

Then

1. there is exactly one `y ∈ B(H)` with `dist (θ_H y) y₁ ≤ dist (θ_H y') y₁` for all
   `y' ∈ B(H)`, the point of `B(H)` closest to `y₁`;
2. for that `y` and all central parts `c ∈ V(A_G)`, `c' ∈ V(A_H)`, the pair `((x, c), (y, c'))`
   is adapted for `G` and `H` (`IsAdaptedPair B B' f aG (x, c) (y, c')`).

## Relation to the source

KP Proposition 14.8.4 (printed p.508) works over a strictly Henselian field `k` with a discrete
valuation; here `k = K`. It reads: pairs `(x̃, ỹ)` of adapted points exist; more precisely, if
`x̃ ∈ B̃(G)` is absolutely special, `ỹ₁ ∈ B̃(H_ℓ)` satisfies `G(ℓ)_x̃ ⊂ H(ℓ)_ỹ₁`, and
`ỹ ∈ B̃(H)` is the unique point closest to `ỹ₁`, then `(x̃, ỹ)` is a pair of adapted points.
Here `ℓ/k` is a finite Galois extension splitting `G` and `H`. KP's proof takes an absolutely
special point from KP Proposition 7.11.4, observes that it remains special in `B̃(G_ℓ)`, and
combines Lemma 14.8.2 over `ℓ` with Lemma 14.8.3.

The statement is the second sentence; the first sentence, existence of pairs of adapted points,
is not part of it. The statement replaces KP's hypothesis that `x̃` is absolutely special by a
weaker one; the section "The specialness hypothesis" below explains this. The other differences
from the second sentence are as follows.

- **Splitting.** Over `K` every connected reductive group is quasi-split (Steinberg's theorem,
  KP Theorem 2.3.3(2)), so the maximal torus `T ⊇ S` is the centralizer `Z_G(S)`, and it splits
  over `ℓ` exactly when `G` does. So "`ℓ` splits `T` and `T'`" is KP's hypothesis that `ℓ`
  splits `G` and `H`, in the form the 7.9.2 embeddings need.
- **Stabilizers.** For `x̃ = (x, c)` the stabilizer `G(ℓ)_x̃` is `G(ℓ)^1_x` (KP Lemma 4.3.3),
  because `g` acts on the central factor by translation by `-ω_G(g)`; it does not depend on
  `c`. So the hypothesis is KP's inclusion `G(ℓ)_x̃ ⊂ H(ℓ)_ỹ₁`, with `x` viewed in `B(G_ℓ)`
  through `θ_G`, and it holds for some central parts exactly when it holds for all.
- **Reduced closest point and central parts.** As in KP Lemma 14.8.3, adaptedness of `(x̃, ỹ)`
  depends only on the reduced parts of `x̃` and `ỹ` (Definition 14.5.1), and the reduced part of
  the point of `B̃(H)` closest to `ỹ₁` is the point `y` of `B(H)` closest to `y₁`, the metric of
  the enlarged building being a product metric. The statement uses the reduced closest point
  and allows any central parts in the conclusion.
- **Metric.** KP's metric on `B̃(H_ℓ) = B(H_ℓ) × V(A_{H_ℓ})` combines a metric on the reduced
  building `B(H_ℓ)`, which restricts on apartments to the Euclidean metric of a Weyl-invariant
  inner product (KP §4.2), with an independent Euclidean metric on `V(A_{H_ℓ})` (KP §4.3.5).
  The statement concerns the reduced factor only; it takes the root distance
  `KPApartmentData.rootDistance` and quantifies over the complete, non-positively curved,
  `H_ℓ(ℓ)`-invariant metrics on `B(H_ℓ)` restricting to it. There is at most one such metric,
  and KP §4.2 shows that it exists. The closest point does not change when the metric is multiplied by a
  constant.
- **Uniqueness of the closest point** is part of the conclusion (KP Proposition 1.1.20 and the
  sentence before Lemma 14.8.3).

Adaptedness over `ℓ`, used in the proof, is with respect to the split component of `G_ℓ`, which
may be larger than the base change of `A_G`. KP Lemma 14.8.1 places `y₁` in the union of the
apartments of the maximal split tori of `H_ℓ` containing that split component, as Lemma 14.8.2
over `ℓ` requires.

The authors' corrections of 1 November 2024 revise the existence and continuity arguments
for Proposition 1.1.20 (PDF pp. 1–3). The Library proves that proposition as
`Langlands.Geometry.Metric.KP.nearestPointProjection` using the squared-distance midpoint
inequality. The corrections leave §14.8 and §7.11.1–7.11.4 unchanged.

## The specialness hypothesis

- **How it differs from the source.** KP Proposition 14.8.4 assumes that `x̃` is absolutely
  special. By KP Definition 7.11.1(2), this means that `x̃` is special over every finite separable
  extension `ℓ'/k`, with `B(G)` viewed in `B(G_{ℓ'})` through the embedding of §7.9.2. The
  statement assumes two cases of this. First, `x` is special in `B(G)`
  (`B.apartment.IsSpecialBuildingPoint x`); this is the case `ℓ' = k`, and Lemma 14.8.3 needs it.
  Second, `θ_G x` is special in `B(G_ℓ)` (`D_G.IsSpecialBuildingPoint (θ_G x)`) for the given
  finite Galois splitting field `ℓ`; this is the case `ℓ' = ℓ`, and Lemma 14.8.2 over `ℓ` needs
  it. KP's proof uses only these two properties of `x̃`. It takes an absolutely special point from
  Proposition 7.11.4 and notes that the point remains special in `B̃(G_ℓ)`.
- **Why the statement implies the source form.** For the finite Galois extension `ℓ/K`, the
  maps satisfying `IsGaloisScalarExtension` are KP's embedding of §7.9.2. This is the uniqueness
  in KP 7.9.2, derived in `Langlands/Geometry/Building/Admissible/ScalarExtension.md`. An
  absolutely special point is special over `K` and over `ℓ`, so it satisfies both hypotheses of
  the statement. The other hypotheses and the conclusion correspond to KP's as described in
  "Relation to the source". So KP's second sentence follows from the statement by weakening the
  hypothesis.
- **The embedding of §7.9.2.** The statement uses KP's embeddings `B(G) → B(G_ℓ)` and
  `B(H) → B(H_ℓ)` of §7.9.2 only for the given finite Galois extension `ℓ/K` that splits `T` and
  `T'`, in the form `IsGaloisScalarExtension`. Absolute specialness involves the embedding for
  every finite separable extension, including non-Galois ones, which KP construct from the
  Chevalley valuation of a quasi-split pinning. This module neither uses nor defines that
  embedding or absolute specialness.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.8.4 and its
proof (printed p.508 / PDF p.539), Lemmas 14.8.1–14.8.3 (printed pp.505–508), Definition 14.5.1
(printed p.500), Proposition 1.1.20, Definition 1.1.8, Lemma 4.3.3, §4.2, §4.3.5, §7.9,
Definition 7.11.1, Proposition 7.11.4, Theorem 2.3.3(2). The authors' corrections of 1 November
2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
