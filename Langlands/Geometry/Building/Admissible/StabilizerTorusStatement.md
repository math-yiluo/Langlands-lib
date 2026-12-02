# Tori through points with nested stabilizers (KP Lemma 14.8.1)

This module states `Langlands.Geometry.Building.StabilizerTorusStatement`: over a finite
extension `ℓ` of the maximal unramified extension `K` of a nonarchimedean local field, if the
stabilizer of a point `x̃` of `B̃(G)` lies in the stabilizer of a point `ỹ` of `B̃(H)`, then
every maximal split torus of `G` whose apartment contains `x̃` lies in a maximal split torus of
`H` whose apartment contains `ỹ`. It states the result and does not prove it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. Let `ℓ` be a
finite extension of `K`, `vℓ` a surjective integer-valued valuation of `ℓ`, and `e` a natural
number with `vℓ(a) = v(a)^e` for all `a ∈ K`; so `vℓ` is the normalized valuation of `ℓ` and
`e` the ramification index of `ℓ/K`. The case `ℓ = K`, `vℓ = v`, `e = 1` is included. Let
`f : G → H` be a closed immersion of `ℓ`-group schemes (`IsClosedSubgroup f`), with building
data `B : IntegerValuationBuildingData vℓ G` and `B' : IntegerValuationBuildingData vℓ H`
(so `G` and `H` are connected reductive, with maximal split tori `S = B.S` and `S' = B'.S`).

Let `x̃ ∈ B̃(G) = B.EnlargedBuilding` and `ỹ ∈ B̃(H) = B'.EnlargedBuilding` satisfy

`B.enlargedStabilizer x̃ ≤ (B'.enlargedStabilizer ỹ).comap f`,

that is, `f` maps the stabilizer of `x̃` in `G(ℓ)` into the stabilizer of `ỹ` in `H(ℓ)`. Let
`g ∈ G(ℓ)` and `x₀ ∈ Ã(S) = B.EnlargedApartment` with `g · x₀ = x̃`
(`B.enlargedTranslatedApartmentMap g x₀ = x̃`), so that `x̃` lies in the enlarged apartment
of the maximal split torus `g S g⁻¹`. Then there are `h ∈ H(ℓ)`, a homomorphism `φ : S → S'`
and `y₀ ∈ Ã(S')` such that

- `f` maps `g S g⁻¹` into `h S' h⁻¹` through `φ`
  (`IntegerValuationBuildingData.IsChartTorusMap B B' f g h φ`), and
- `ỹ = h · y₀` lies in the enlarged apartment of `h S' h⁻¹`.

## Relation to the source

KP Lemma 14.8.1 (printed p.505) is stated over a strictly Henselian field `k` with a discrete
valuation, for points `x ∈ B(G)` and `y ∈ B(H)` of the reduced buildings with
`G(k)^1_x ⊂ H(k)^1_y`: for every maximal `k`-split torus `S ⊂ G` whose apartment contains `x`
there is a maximal `k`-split torus `T ⊂ H` containing `S` whose apartment contains `y`. The
field `ℓ` here is such a field: it is Henselian, being a finite extension of the Henselian field
`K`, and its residue field is an algebraic extension of the separably closed residue field of
`K`.

The statement uses enlarged points instead of reduced ones. This changes nothing.

- An element of `G(ℓ)` acts on `B̃(G) = B(G) × V(A_G)` diagonally, on the second factor by
  translation by `-ω_G(g)` (`IntegerValuationBuildingData.valuationHom`). So the full
  stabilizer of `x̃ = (x, c)` is `G(ℓ)_x ∩ ker ω_G = G(ℓ)^1_x`, for every `c`, and the
  hypothesis is KP's `G(ℓ)^1_x ⊂ H(ℓ)^1_y` for the reduced parts `x`, `y` of `x̃`, `ỹ`.
- The enlarged apartment of a maximal split torus is its apartment times `V(A_G)`, so `x̃`
  lies in the enlarged apartment exactly when `x` lies in the apartment.

The maximal split tori of `G` are the conjugates `g S g⁻¹`, `g ∈ G(ℓ)`, and the apartment of
`g S g⁻¹` is `g · A(S)`; the statement quantifies over every `g` and `x₀` with `g · x₀ = x̃`,
which covers every maximal split torus whose apartment contains `x̃` (a torus is represented by
several `g`, and the conclusion is required for each). In the same way the conclusion "a
maximal split torus `T ⊂ H` containing `S`" is the torus `h S' h⁻¹` with
`f ∘ (g S g⁻¹ ↪ G) = (h S' h⁻¹ ↪ H) ∘ φ`. KP's proof goes through the Bruhat–Tits group
scheme of `H` at `y` and Proposition 9.3.5(2); this module only states the result.

The authors' corrections of 1 November 2024 list no change to Lemma 14.8.1.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Lemma 14.8.1 and the
opening paragraph of §14.8 (printed p.505 / PDF p.536), Definition 4.3.2 and §4.3 for the
enlarged building. The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
