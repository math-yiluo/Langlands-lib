# Existence of adapted points over the maximal unramified extension (KP Proposition 14.8.4)

This module states `Langlands.Geometry.Building.HenselianAdaptedExistenceStatement`: over the
maximal unramified extension `K` of a nonarchimedean local field, for connected reductive
`K`-groups `G ⊆ H`, pairs of adapted points exist. This is the first sentence of KP
Proposition 14.8.4. It states the result and does not prove it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. Let `f : G → H` be
a closed immersion of `K`-group schemes (`IsClosedSubgroup f`) with building data
`B : MaximalUnramified.BuildingData F G` and `B' : MaximalUnramified.BuildingData F H`. The
building data include connected reductivity of `G` and `H`, a maximal split torus of each, and
the apartment classes defining `B(G) = B.ReducedBuilding` and `B(H) = B'.ReducedBuilding`. Let
`aG : A → G` be the split component `A_G` of `G` (`IsSplitComponent aG`).

Then there are `x̃ ∈ B̃(G) = B.EnlargedBuilding` and `ỹ ∈ B̃(H) = B'.EnlargedBuilding` such that
`(x̃, ỹ)` is a pair of adapted points for `G` and `H`
(`IntegerValuationBuildingData.IsAdaptedPair B B' f aG x̃ ỹ`, KP Definition 14.5.1 in the form
of Remark 14.5.2).

## Relation to the source

KP Proposition 14.8.4 (printed p.508) works over a strictly Henselian field `k` with a discrete
valuation, for a connected reductive `k`-group `H` and a connected reductive subgroup `G`, the
setting of the first paragraph of KP §14.3. The field `K` is such a field: it is Henselian,
being algebraic over the complete field `F`, and its residue field is separably closed. The
first sentence of the proposition reads "Pairs `(x̃, ỹ)` of adapted points exist"; the
statement is this sentence, with the enlarged buildings `B̃(G)` and `B̃(H)` of KP Definition
4.3.2 given by `B.EnlargedBuilding` and `B'.EnlargedBuilding`.

KP's proof takes an absolutely special point `x̃ ∈ B̃(G)` (KP Proposition 7.11.4), a finite
Galois extension `ℓ/k` splitting `G` and `H` and a point `ỹ₁ ∈ B̃(H_ℓ)` whose stabilizer contains
that of `x̃`, and shows that the point of `B̃(H)` closest to `ỹ₁` is adapted to `x̃`, by Lemma
14.8.2 over `ℓ` and Lemma 14.8.3.

The building data are supplied, not constructed: the statement quantifies over all building
data `B`, `B'` of `G` and `H` over the normalized valuation of `K`.

The authors' corrections of 1 November 2024 list no change to §14.8 or to §7.11.1–7.11.4.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.8.4 and its
proof (printed p.508 / PDF p.539), the first paragraph of §14.3, Definition 14.5.1 and Remark
14.5.2 (printed p.500), Definition 4.3.2, Proposition 7.11.4. The authors' corrections of
1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
