# Adapted pairs for split groups (KP Lemma 14.8.2)

This module states `Langlands.Geometry.Building.SplitAdaptedStatement`: over a finite extension
`ℓ` of the maximal unramified extension `K` of a nonarchimedean local field, for split connected
reductive groups `G ⊆ H`, a special point `x̃ ∈ B̃(G)` and a point `ỹ ∈ B̃(H)_{A_G}` whose
stabilizer contains that of `x̃` form an adapted pair, and adapted pairs exist. It states the
result and does not prove it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. Let `ℓ` be a
finite extension of `K`, `vℓ` a surjective integer-valued valuation of `ℓ`, and `e` a natural
number with `vℓ(a) = v(a)^e` for all `a ∈ K`; so `vℓ` is the normalized valuation of `ℓ` and
`e` the ramification index of `ℓ/K`. The case `ℓ = K`, `vℓ = v`, `e = 1` is included. Let
`f : G → H` be a closed immersion of `ℓ`-group schemes (`IsClosedSubgroup f`), with building
data `B : IntegerValuationBuildingData vℓ G` and `B' : IntegerValuationBuildingData vℓ H`.
Assume that `G` and `H` are split: the maximal split tori `B.i : S → G` and `B'.i : S' → H`
are maximal tori (`IsMaximalTorus`). Let `aG : A → G` be the split component `A_G` of `G`
(`IsSplitComponent aG`). Then:

1. for all `x̃ ∈ B̃(G) = B.EnlargedBuilding` and `ỹ ∈ B̃(H) = B'.EnlargedBuilding` such that
   - the reduced part of `x̃` is special (`B.apartment.IsSpecialBuildingPoint x̃.1`),
   - `ỹ` lies in `B̃(H)_{A_G}`, the union of the enlarged apartments of the maximal split tori
     of `H` containing `f(A_G)` (`B'.enlargedTorusLocus (aG ≫ f)`), and
   - `f` maps the stabilizer of `x̃` in `G(ℓ)` into the stabilizer of `ỹ` in `H(ℓ)`
     (`B.enlargedStabilizer x̃ ≤ (B'.enlargedStabilizer ỹ).comap f`),

   the pair `(x̃, ỹ)` is adapted
   (`IntegerValuationBuildingData.IsAdaptedPair B B' f aG x̃ ỹ`);
2. there exist `x̃ ∈ B̃(G)` and `ỹ ∈ B̃(H)` with `(x̃, ỹ)` adapted.

## Relation to the source

KP Lemma 14.8.2 (printed pp.506–507) works over a strictly Henselian field `k` with a discrete
valuation, for split `G` and `H`: if `x ∈ B(G)` is special and `y ∈ B(M)`, `M = Z_H(A_G)`,
satisfies `G(k)^1_x ⊂ M(k)^1_y`, then `(x, y)` is a pair of adapted points; in particular pairs
of adapted points `(x̃, ỹ)` for `G` and `H` exist. The field `ℓ` here is such a field: it is
Henselian, being a finite extension of the Henselian field `K`, and its residue field is an
algebraic extension of the separably closed residue field of `K`.

The statement is the enlarged form of part 1, in the language of Remark 14.5.2, in which the
pair `(x̃, ỹ)` with `ỹ ∈ B̃(H)_{A_G}` is adapted exactly when `(x, y_M)` is, `y_M ∈ B(M)` being
the image of `ỹ` under `B̃(H)_{A_G} → B(M)`. The hypotheses correspond as follows.

- The stabilizer of `x̃ = (x, c)` in `G(ℓ)` is `G(ℓ)^1_x`, because `g ∈ G(ℓ)` acts on the
  central factor `V(A_G)` by translation by `-ω_G(g)` (`valuationHom`); likewise for `ỹ`.
- `G(ℓ)^1_x ⊂ H(ℓ)_ỹ` is equivalent to KP's `G(ℓ)^1_x ⊂ M(ℓ)^1_{y_M}`: since `G ⊂ M`, both
  sides only involve `M(ℓ) ∩ H(ℓ)_ỹ`, which is `M(ℓ)^1_{y_M}` by KP Corollary 9.7.3 and
  Lemma 4.3.3. This is the case `v = 0` of the equivalence stated in Remark 14.5.2 for
  condition (3) of Definition 14.5.1.
- Every point `y_M ∈ B(M)` is the image of points `ỹ ∈ B̃(H)_{A_G}`, and adaptedness of
  `(x̃, ỹ)` does not depend on the choice of `ỹ` over `y_M` nor on the central part of `x̃`, so
  part 1 covers every pair of KP's lemma.

"Split" is expressed by asking that the maximal split torus of the building data be a maximal
torus; the special-point predicate is KP Definition 1.3.39 for the affine root system of the
apartment, transported by `G(ℓ)` (`KPApartmentData.IsSpecialBuildingPoint`).

The authors' corrections of 1 November 2024 list no change to Lemma 14.8.2 or to §14.5.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Lemma 14.8.2 (printed
pp.506–507 / PDF pp.537–538), Definition 14.5.1 and Remark 14.5.2 (printed p.500 / PDF p.531),
Corollary 9.7.3, Lemma 4.3.3. The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
