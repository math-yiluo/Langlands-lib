# Adapted pairs with an absolutely special source point (KP Proposition 14.8.4)

This module states
`Langlands.Geometry.Building.HenselianAbsolutelySpecialAdaptedStatement`: over the maximal
unramified extension `K` of a nonarchimedean local field, for connected reductive `K`-groups
`G ⊆ H`, the second sentence of KP Proposition 14.8.4 with KP's hypothesis that the source point
is absolutely special. It states the result and does not prove it.

## Statement

The setting is that of `Langlands.Geometry.Building.HenselianAdaptedStatement`, described in
`Langlands/Geometry/Building/Admissible/HenselianAdaptedStatement.md`. Let `F` be a
nonarchimedean local field, `K = inertiaFixedField F` with the normalized valuation
`v = MaximalUnramified.valuation F`, `f : G → H` a closed immersion of `K`-group schemes
(`IsClosedSubgroup f`) with building data `B : MaximalUnramified.BuildingData F G` and
`B' : MaximalUnramified.BuildingData F H` (maximal split tori `S`, `S'`), and `aG : A → G` the
split component of `G` (`IsSplitComponent aG`). In addition, let
`Z : TorusCentralizerTorusData B.i` be a torus representing the centralizer `Z_G(S)` of `S`
in `G`.

Let `t : T → G`, `t' : T' → H` be maximal tori with `s : S → T`, `s' : S' → T'`, let `ℓ/K` be a
finite Galois extension with a surjective integer valuation `vℓ` and a natural number `e` with
`vℓ(a) = v(a)^e` for `a ∈ K`, such that the base changes `t_ℓ`, `t'_ℓ` are maximal split tori
(`hT`, `hT'`), with apartment classes `D_G`, `D_H` for the order function of `vℓ`, and let
`θ_G : B(G) → D_G.ReducedBuilding` and `θ_H : B(H) → D_H.ReducedBuilding` satisfy
`IsGaloisScalarExtension ℓ vℓ t B s D_G e θ_G` and
`IsGaloisScalarExtension ℓ vℓ t' B' s' D_H e θ_H`. Let `B_ℓ`, `B'_ℓ` be the building data of
`G_ℓ`, `H_ℓ` over `vℓ` built from `t_ℓ`, `t'_ℓ`, `D_G`, `D_H`, any centralizer data and the
compatibility proofs, let `f_ℓ` be the base change of `f`, and give `D_H.ReducedBuilding` a
complete, non-positively curved (`Langlands.Geometry.Metric.KP.IsNonpositivelyCurved`),
`H_ℓ(ℓ)`-invariant (`IsIsometricSMul`) metric whose restriction to every apartment is the root
distance (`KPApartmentData.IsRootDistanceMetric`).

Let `x ∈ B(G)` and `y₁ ∈ B(H_ℓ)` be such that

- `x` is absolutely special for the family
  `quasiSplitScalarExtensions (MaximalUnramified.valuation_surjective F)
  (MaximalUnramified.valuationSubring_isHenselian F) Z
  (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)`
  (`IntegerValuationBuildingData.IsAbsolutelySpecial`, KP Definition 7.11.1(2)); that is, for
  every finite separable extension `ℓ'/K`, including `ℓ' = K`, the image of `x` under the
  family's embedding `B(G) → B(G_{ℓ'})` of §7.9.2 is special;
- for some central parts `c`, `c'`, the map `f_ℓ` sends the stabilizer of `(θ_G x, c)` in
  `G_ℓ(ℓ)` into the stabilizer of `(y₁, c')` in `H_ℓ(ℓ)`
  (`B_ℓ.enlargedStabilizer (θ_G x, c) ≤ (B'_ℓ.enlargedStabilizer (y₁, c')).comap f_ℓ`).

Then

1. there is exactly one `y ∈ B(H)` with `dist (θ_H y) y₁ ≤ dist (θ_H y') y₁` for all
   `y' ∈ B(H)`, the point of `B(H)` closest to `y₁`;
2. for that `y` and all central parts `c`, `c'`, the pair `((x, c), (y, c'))` is adapted for
   `G` and `H` (`IsAdaptedPair B B' f aG (x, c) (y, c')`).

The family `quasiSplitScalarExtensions` requires `G` to be quasi-split; over `K` this holds for
every connected reductive group (`MaximalUnramified.isQuasiSplit`, Steinberg's theorem, KP
Theorem 2.3.3(2)). It depends on choices of splitting fields, pinnings and building data over
each extension, and on `Z`; the statement holds for every `Z` and the family built from it.

## Relation to the source

KP Proposition 14.8.4 (printed p. 508, PDF p. 539) reads: pairs `(x̃, ỹ)` of adapted points
exist; more precisely, if `x̃ ∈ B̃(G)` is absolutely special, `ỹ₁ ∈ B̃(H_ℓ)` satisfies
`G(ℓ)_x̃ ⊂ H(ℓ)_ỹ₁`, and `ỹ ∈ B̃(H)` is the unique point closest to `ỹ₁`, then `(x̃, ỹ)` is a
pair of adapted points. This module states the second sentence with the source's hypothesis on
`x̃`; the existence assertion is the first sentence of the proposition. The treatment of
splitting, stabilizers, the reduced closest point, central parts and the metric is the same as
in `HenselianAdaptedStatement`, and its page explains how each corresponds to the source.

Absolute specialness in KP Definition 7.11.1(2) uses the embeddings `B(G) → B(G_{ℓ'})` of
§7.9.2 for all finite separable `ℓ'/K`. Here they are the members of
`quasiSplitScalarExtensions`. KP's proof of Proposition 14.8.4 uses absolute specialness only
through two consequences: `x̃` is special in `B̃(G)` (Lemma 14.8.3) and remains special in
`B̃(G_ℓ)` (Lemma 14.8.2 over `ℓ`). The predicate `IsAbsolutelySpecial` gives specialness in
the target building data chosen by the family, so two comparisons are needed to transfer it to
the premises of `HenselianAdaptedStatement`:

1. the member of the family over `K` (the identity extension) must reflect ordinary
   specialness in `B(G)`;
2. the member over `ℓ` must agree with `θ_G` after a comparison of the target building data
   over `ℓ` that preserves ordinary specialness.

Since `K` is Henselian, `vℓ` is the normalization of the unique extension of `v` to `ℓ` and `e`
is the ramification index, so `vℓ` and `e` are the valuation and ramification index of the
member over `ℓ`. Given these two comparisons, the two instances of `IsAbsolutelySpecial` yield
the specialness premises of `HenselianAdaptedStatement`, and the statement follows from it.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.8.4 and its
proof (printed p. 508, PDF p. 539), Lemmas 14.8.2 and 14.8.3 (printed pp. 506–508),
§7.9.2 (printed p. 275), Definition 7.11.1(2) (printed p. 278), Theorem 2.3.3(2). The authors'
corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, leave §14.8, §7.9.2 and
Definition 7.11.1(2) unchanged. Elsewhere in §7.11 they amend Remark 7.11.9(1) (p. 36 of the
corrections), which is not used here.
