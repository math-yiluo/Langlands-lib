# Towers whose levels are relative cohomology of fixed vectors

The module `Langlands.Shimura.SmallLevelRelativeCohomologyTower` combines the comparison of
fixed-vector and full relative cohomology (module `Langlands.Shimura.LevelRelativeCohomologyColimit`)
with the tower criterion of `Langlands.Shimura.SmallLevelTowerEquiv`. Suppose that sufficiently
small levels exist and that the levels `Φ(U)` attached to them are cofinal among the open
subgroups of `G(A_f)`: every open subgroup contains `Φ(U)` for some sufficiently small `U`. If a
presheaf on the sufficiently small levels becomes, after extension of scalars to `ℂ`, the
relative Lie algebra cohomology of the vectors fixed by the levels `Φ(U)` of smooth
representations, with a finite-dimensional Lie algebra, then the tower of each level-trivial
complexified finite power of the presheaf is the relative Lie algebra cohomology of all vectors.
Without the cofinality hypothesis the images of the levels need not exhaust the cohomology of
all vectors: if `Φ` takes every level to one compact open subgroup `K₀`, all these images lie in
the image of `H^q(𝔤, K; W_χ^{K₀} ⊗ E_χ)`. This is the passage from
a level-wise form of Matsushima's formula to its form for the limit over levels (Harris–Taylor
2001, §III.2, printed p. 103).

## Setting

In the namespace `Langlands.Shimura.SmallLevelGaloisTower`:

- `σ` is an algebra with involution over `ℚ` and `G(A_f) = σ.FiniteAdelicPoints`;
- `Φ : σ.SmallLevelCategory ⥤ CompactOpenLevel G(A_f)` is a functor from the sufficiently small
  levels to the compact open levels of `G(A_f)`;
- for each `χ` in an index type `X`, `σG χ` is a representation of `G(A_f)` on a complex vector
  space `W χ`, commuting (`hK χ`, `hL χ`) with an action `(σK χ, σL χ)` of a Harish-Chandra pair
  `P` for `(K, L)`, and `(ξK χ, ξL χ)` is an action of the pair on `E χ`.

`levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q` is the presheaf

  `U ↦ ⨁_χ H^q(P; W_χ^{Φ(U)} ⊗ E_χ)`

on the sufficiently small levels: the direct sum (`directSumPresheaf`) over `χ` of
`levelTensorCohomologyPresheaf` composed with `Φ`. `levelCohomologyDirectSumLeg U` is the map from
its value at `U` to `⨁_χ H^q(P; W_χ ⊗ E_χ)` given in each summand by `levelCohomologyLeg (Φ U)`,
the map induced by the inclusion of `Φ(U)`-fixed vectors.

## Properties of the maps

- `levelCohomologyDirectSumLeg_map`: if `Φ` sends every transporter `b` to the arrow with element
  `(unop b.element)⁻¹` (hypothesis `hΦ`), then
  `levelCohomologyDirectSumLeg V (presheaf map of b x) = ⨁_χ σ_χ((unop b.element)⁻¹) (levelCohomologyDirectSumLeg U x)`,
  where `σ_χ` is the action `P.tensorCohomologyRepresentation` of `G(A_f)` on
  `H^q(P; W_χ ⊗ E_χ)`. This is `levelCohomologyLeg_map` in each summand.
- `levelCohomologyDirectSumLeg_injective`: if every `σG χ` is smooth, the maps are injective,
  by `levelCohomologyLeg_injective` in each summand (`DirectSum.lmap_injective`).
- `exists_levelCohomologyDirectSumLeg_eq_lof`: if every `σG χ` is smooth, `L` is
  finite-dimensional and every open subgroup of `G(A_f)` contains some `Φ(U)` (hypothesis `hΦO`),
  then every vector `lof χ c` of a single summand is the image of `lof χ y` at some level `U`, by
  `exists_levelCohomologyLeg_eq`.

## The tower

`nonempty_levelCohomologyDirectSum_towerEquiv`: let `Hb` be a presheaf of `k`-modules on the
sufficiently small levels, for a field `k` with an algebra structure on `ℂ`, and

  `Θ : ℂ ⊗_k Hb ≅ levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q`

an isomorphism of presheaves. Assume `hΦ` and `hΦO`, that every `σG χ` is smooth, that `L` is
finite-dimensional, and that sufficiently small levels exist (`[Nonempty σ.SmallLevelCategory]`).
Then for every finite type `I` such that `complexPiPresheaf Hb I`, the presheaf
`U ↦ ℂ ⊗_k (I → Hb(U))`, is level-trivial (hypothesis `hF : IsLevelTrivial (complexPiPresheaf Hb I)`,
needed to form its tower `towerAction`), this tower is isomorphic, as a representation of
`G(A_f)`, to

  `⨁_{(j, χ) ∈ I × X} H^q(P; W_χ ⊗ E_χ)`

with the action `P.tensorCohomologyRepresentation` of `σG χ` on the summand `(j, χ)`. The proof
applies `nonempty_complexPiPresheaf_towerEquiv` to the maps `levelCohomologyDirectSumLeg` and the
three properties above.
