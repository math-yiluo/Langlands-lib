# Independence of the quasi-split scalar extension from its choices

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
§7.9.2, printed p. 275 (PDF p. 306), and Proposition 6.1.22, printed
p. 208 (PDF p. 239). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave §7.9.2 unchanged.

## The statement

`QuasiSplitScalarExtensionIndependenceStatement` quantifies over:

- a field `k` with a surjective integer valuation `v` (`hv`) whose
  valuation ring is Henselian (`hH`), and a finite separable extension
  `ℓ/k`;
- a smooth affine group scheme `G` over `k`, locally of finite type, and
  building data `B : IntegerValuationBuildingData v G` with maximal split
  torus `B.S`;
- for `i = 1, 2`: a finite Galois extension `K_i/k` containing `ℓ`
  (`IsScalarTower k ℓ K_i`, with `K_i/ℓ` finite Galois), a
  Galois-compatible pinning `P_i : GaloisCompatiblePinningData k K_i G`
  whose descended torus represents the centralizer of `B.S` (`hj_i`) and
  is a closed subgroup (`hjc_i`), building data
  `C_i : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ)
  (baseChanged k ℓ G)` for the integer-normalized valuation of `ℓ`, and a
  largest split subtorus `a_i` of the base change to `ℓ` of the torus of
  `P_i` (`ha_i`) that is the maximal split torus of `C_i`
  (`hCa_i : a_i ≫ (inclusion of P_i)_ℓ = C_i.i`);
- an isomorphism `e : C₁.S ≅ C₂.S` of the two maximal split tori over
  `ℓ` with `h : C₁.i ≫ 𝟙 = e ≫ C₂.i`, and a point
  `x : B.ReducedBuilding`.

Let `θ_i` be the embedding of
`quasiSplitFiniteSeparableExtension hv hH P_i B hj_i hjc_i C_i a_i ha_i hCa_i`,
a map from `B.ReducedBuilding` to `C_i.ReducedBuilding`. The statement
asserts

`C₁.buildingComparison C₂ e (Iso.refl _) h (θ₁ x) = θ₂ x`.

Here `IntegerValuationBuildingData.buildingComparison` (module
`IntegerValuationBuildingComparison`) is the equivalence of reduced
buildings between two building data of the same group for the same
valuation, determined by an isomorphism of their maximal split tori
compatible with the inclusions. It is equivariant for the rational points
and sends the apartment chart of `C₁` to the apartment chart of `C₂`. So
the statement says that, once the two target buildings are identified,
the embedding does not depend on the splitting field `K`, the pinning `P`
or the target building data `C`. The building data `B` over `k` and its
maximal split torus are fixed. The two tori of `P₁` and `P₂` represent
the same centralizer of `B.S`, and the two maximal split tori `C₁.S` and
`C₂.S` are largest split subtori of its base change to `ℓ`.

The typeclass assumptions `[Smooth G.X.hom]` and
`[LocallyOfFiniteType G.X.hom]` are those of
`quasiSplitFiniteSeparableExtension`. For building data they hold
automatically, because `B.isConnectedReductive` contains smoothness of
`G`. The instances `FiniteDimensional ℓ K_i` and `IsGalois ℓ K_i` hold in
any tower `k ⊆ ℓ ⊆ K_i` with `K_i/k` finite Galois.

## Relation to the source

In §7.9.2 the source defines, for a connected reductive quasi-split group
`G` and a finite extension `ℓ/k`, an injection of the apartment `A` of a
maximally split maximal torus `T` into the apartment of `T_ℓ`. A
`k`-pinning of `G` gives a point `o ∈ A` and, viewed as an `ℓ`-pinning, a
point `o_ℓ ∈ A(T_ℓ)`. The injection sends `o` to `o_ℓ` and has the natural
map `V(T) → V(T_ℓ)` as linear part. For a second `k`-pinning with points
`o'` and `o'_ℓ`, Proposition 6.1.22 gives `o' - o = o'_ℓ - o_ℓ`, so the
injection does not depend on the pinning. The induced embedding of
buildings is then `G(k)`-equivariant. The source measures both apartments
with one valuation, the unique extension of the valuation of `k` to `ℓ`.
The Library measures the apartment over `ℓ` with the integer-normalized
valuation, which multiplies distances over `ℓ` by the ramification index
`e(ℓ/k)`. In this normalization the source identity reads
`o'_ℓ - o_ℓ = e(ℓ/k) · (o' - o)`.

The module `QuasiSplitFiniteSeparableExtension` proves for each choice
that `θ_i` sends the Chevalley point of `P_i` to the Chevalley point of
the restricted pinning `P_i.baseChangeTower ℓ`
(`quasiSplitFiniteSeparableExtension_chevalleyPoint`), and that `θ_i` is
affine on the apartment of `B.S` with linear part `e(ℓ/k)` times the
natural cocharacter map (`quasiSplitFiniteSeparableExtension_apartmentMap_vadd`).
It is also equivariant for `rationalExtend k ℓ G`. With the source identity
above, and with the fact that the comparison `buildingComparison` is
affine on apartments with linear part induced by the torus isomorphism
`e`, the two maps agree
on the apartment of `B.S`. Both are equivariant for `G(k)`, and every point
of the reduced building is a `G(k)`-translate of a point of the
apartment. So the two maps agree everywhere.

This module states the result and does not prove it.
