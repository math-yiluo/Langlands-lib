# Existence of adapted pairs with an absolutely special source point (KP Proposition 14.8.4)

This module states
`Langlands.Geometry.Building.HenselianAbsolutelySpecialExistenceStatement`: over the maximal
unramified extension `K` of a nonarchimedean local field, for connected reductive `K`-groups
`G ⊆ H`, there is a pair of adapted points whose first point is absolutely special. This is the
first sentence of KP Proposition 14.8.4 in the form its proof gives. It states the result and
does not prove it.

## Statement

Let `F` be a nonarchimedean local field and `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`. Let `f : G → H` be
a closed immersion of `K`-group schemes (`IsClosedSubgroup f`) with building data
`B : MaximalUnramified.BuildingData F G` and `B' : MaximalUnramified.BuildingData F H`, let
`aG : A → G` be the split component `A_G` of `G` (`IsSplitComponent aG`), and let
`Z : TorusCentralizerTorusData B.i` be a torus representing the centralizer of the maximal
split torus of `B` in `G`.

Then there are `x̃ ∈ B̃(G) = B.EnlargedBuilding` and `ỹ ∈ B̃(H) = B'.EnlargedBuilding` such that

- `x̃` is absolutely special for the family
  `quasiSplitScalarExtensions (MaximalUnramified.valuation_surjective F)
  (MaximalUnramified.valuationSubring_isHenselian F) Z
  (MaximalUnramified.isQuasiSplit F B.isConnectedReductive)`
  (`IntegerValuationBuildingData.IsAbsolutelySpecialEnlarged`: the reduced projection of `x̃`
  is absolutely special in the sense of KP Definition 7.11.1(2));
- `(x̃, ỹ)` is a pair of adapted points for `G` and `H`
  (`IntegerValuationBuildingData.IsAdaptedPair B B' f aG x̃ ỹ`, KP Definition 14.5.1 in the
  form of Remark 14.5.2).

The family `quasiSplitScalarExtensions` supplies the embedding `B(G) → B(G_ℓ)` of §7.9.2 for
every finite separable extension `ℓ/K`, including `ℓ = K`. It requires `G` to be quasi-split,
which holds over `K` for every connected reductive group (`MaximalUnramified.isQuasiSplit`,
Steinberg's theorem, KP Theorem 2.3.3(2)). The family depends on choices of splitting fields,
pinnings and building data over each extension, and on `Z`; the statement holds for every `Z`
and the family built from it.

## Relation to the source

KP Proposition 14.8.4 (printed p. 508, PDF p. 539) begins "Pairs `(x̃, ỹ)` of adapted points
exist". Its proof takes an absolutely special point `x̃ ∈ B̃(G)`, which exists by KP Proposition
7.11.4, a finite Galois extension `ℓ/k` splitting `G` and `H` and a point `ỹ₁ ∈ B̃(H_ℓ)` with
`G(ℓ)_x̃ ⊂ H(ℓ)_ỹ₁`, and shows by Lemma 14.8.2 over `ℓ` and Lemma 14.8.3 that the point of
`B̃(H)` closest to `ỹ₁` is adapted to `x̃`. The pair it produces therefore has an absolutely
special first point; the statement records this. It strengthens
`Langlands.Geometry.Building.HenselianAdaptedExistenceStatement`, which asserts only that an
adapted pair exists.

The enlarged buildings `B̃(G)` and `B̃(H)` of KP Definition 4.3.2 are `B.EnlargedBuilding` and
`B'.EnlargedBuilding`. Absolute specialness of a point of the enlarged building is absolute
specialness of its reduced projection (`IsAbsolutelySpecialEnlarged`); specialness is defined
through the action on apartments, and the enlarged building is the product of the reduced
building with `V(A_G)`, on which no specialness condition is imposed. The building data are
supplied, not constructed.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Proposition 14.8.4 and its
proof (printed p. 508, PDF p. 539), Lemmas 14.8.2 and 14.8.3 (printed pp. 506–508), Definition
14.5.1 and Remark 14.5.2 (printed p. 500), Definition 4.3.2, §7.9.2 (printed p. 275), Definition
7.11.1(2) and Proposition 7.11.4 (printed pp. 278–280), Theorem 2.3.3(2). The authors'
corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, leave §14.8 and §7.9.2
unchanged. In §7.11 the correction on p. 36 removes the ramification hypothesis from case (1) of
Remark 7.11.9 (printed p. 281, PDF p. 312), which concerns when extra special and absolutely
special points coincide; Definition 7.11.1(2), Proposition 7.11.4 and Proposition 14.8.4 apply
as cited.
