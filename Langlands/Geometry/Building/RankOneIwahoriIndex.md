# The Iwahori index at a vertex of a rank-one apartment

Module `Langlands.Geometry.Building.RankOneIwahoriIndex`, namespace
`Langlands.Geometry.Building`.

This module compares the Iwahori subgroups of the two chambers `Ca = (n, n + 1)` and
`Ca' = (n - 1, n)` adjacent to a vertex `x` of coordinate `n` in a rank-one chart. It shows
that `[I_{Ca} : I_{Ca} ∩ I_{Ca'}]` is an index between two affine root groups. The argument is
the rank-one case of the Iwahori factorization (KP Axiom 4.1.16). The module states no target
proposition.

## A general index lemma

- `relIndex_eq_relIndex_of_forall_exists`: for subgroups `U ≤ H` and `J` of a group, if every
  `h ∈ H` can be written `h = u k` with `u ∈ U` and `k ∈ J`, then `[H : H ∩ J] = [U : U ∩ J]`
  (`Subgroup.relIndex`). The map `U/(U ∩ J) → H/(H ∩ J)` is a bijection.

## Closed chambers in a rank-one chart

In namespace `ValuationBuildingData`:

- `RankOneChart.exists_facet_eq_Ioo`: some point with coordinate `k + ½` has facet
  `T.coord⁻¹ (k, k + 1)`.
- `RankOneChart.mem_buildingFacetClosure_iff`: under the apartment axioms, the image of a point
  `z` lies in the closure of the building facet `apartmentMap '' T.coord⁻¹ (k, k + 1)` iff
  `k ≤ T.coord z ≤ k + 1` (`buildingFacetClosure_eq_image`, `RankOneChart.mem_facetClosure_iff`).

## The image of a chamber under the reflection at a vertex

In namespace `ParahoricBuildingData.IsBuildingTitsSystem`, under the apartment axioms and KP
Axiom 4.1.9 for `Ca = T.coord⁻¹ (n, n + 1)`:

- `smul_eq_left_neighbor`: let `x` have coordinate `n`, and let `m ∈ N(F) ∩ G(F)^0` stabilize
  the facet of the image of `x` without lying in `I_{Ca}`. Then `m · Ca = T.coord⁻¹ (n - 1, n)`.
  Proof:
  1. `m · Ca` is an apartment chamber, because `N(F)` acts through the extended affine Weyl
     group (`range_le_extendedAffineWeylGroup`). Its stabilizer is `m I_{Ca} m⁻¹`
     (`normalizer_smul_image_apartmentMap`, `zeroStabilizerIn_smul`).
  2. `m I_{Ca} m⁻¹` lies in the stabilizer of the facet of `x`. By the Tits-system axiom the
     facet of `x` therefore lies in the closure of `m · Ca`.
  3. So `m · Ca = (k, k + 1)` with `k ≤ n ≤ k + 1`.
  4. `k = n` would give `m I_{Ca} m⁻¹ = I_{Ca}`, hence `m ∈ I_{Ca}`
     (`conjugate_borel_eq_self_iff`). So `k = n - 1`.

## Roots `{±a, ±2a}` and least functionals

In namespace `ParahoricBuildingData`:

- `indivisiblePositiveRoots_eq_of_relativeRoots_eq`: if the relative roots are
  `{a, -a, 2a, -2a}` and `⟨a, ν⟩ > 0`, the only indivisible root positive on `ν` is `a`. The
  proof compares integer pairings with `ν`.
- `relativeRoots_eq_neg`: the same set is `{-a, a, 2(-a), -2(-a)}`.
- `rootForm_neg`: `rootForm (-a) = -rootForm a`.
- `isLeastNonnegativeFunctional_of_chart`: on the chamber `(k, k + 1)` of a chart, the
  functional `κ (coord − e)` with derivative `α` is the least non-negative one
  (`IsLeastNonnegativeFunctional`, the `ψ_a` of KP Axiom 4.1.16) when `κ > 0`, `e = k` or
  `κ < 0`, `e = k + 1`. Any other non-negative functional with the same derivative differs from
  it by a constant, and points of the chamber near the end `e` show that constant is `≥ 0`.

## The Iwahori subgroups of two adjacent chambers

- `zeroStabilizerUnipotentPoints_eq_affineRootGroup`: if the only indivisible root positive on
  `ν` is `b`, the ordered-product clause of the Iwahori decomposition
  (`IsOrderedRootProductBijective`, a product with one factor) gives
  `U(ν)(F) ∩ I = U_{ψ_b}` for the least non-negative functional `ψ_b`.
- `relIndex_zeroStabilizer_left_neighbor`: assume the relative roots are `{a, -a, 2a, -2a}`,
  `rootForm a (z -ᵥ z') = c (coord z − coord z')` with `c > 0`, `x` has coordinate `n`, and `ψ`
  has derivative `a` and vanishes at `x`. Assume the Iwahori decompositions at `Ca` and `Ca'`
  for a cocharacter `ν` with `⟨a, ν⟩ > 0`. Then

  ```text
  [I_{Ca} : I_{Ca} ∩ I_{Ca'}] = [U_{a,ψ} : U_{a,ψ+c}]
  ```

  (indices of subgroups of `G(F)`, with `I_Y = P.zeroStabilizer (apartmentMap '' Y)`). Proof:
  1. The least non-negative functionals are `ψ` and `−ψ + c` on `Ca`, and `ψ + c` and `−ψ` on
     `Ca'`.
  2. So `U(ν) ∩ I_{Ca} = U_{a,ψ}`, `U(ν) ∩ I_{Ca'} = U_{a,ψ+c}`,
     `U(−ν) ∩ I_{Ca} = U_{−a,−ψ+c}` and `U(−ν) ∩ I_{Ca'} = U_{−a,−ψ}`.
  3. Write an element of `I_{Ca}` as `u z v` (`range_product`). Then `z ∈ Z(F)^0 ⊆ I_{Ca'}`
     (`map_centralizerZero_le`) and `v ∈ U_{−a,−ψ+c} ⊆ U_{−a,−ψ} ⊆ I_{Ca'}`
     (`affineRootGroup_add_const_antitone`).
  4. The general index lemma gives `[I_{Ca} : I_{Ca} ∩ I_{Ca'}] = [U(ν) ∩ I_{Ca} : U(ν) ∩
     I_{Ca} ∩ I_{Ca'}]`, which is `[U_{a,ψ} : U_{a,ψ+c}]`.
