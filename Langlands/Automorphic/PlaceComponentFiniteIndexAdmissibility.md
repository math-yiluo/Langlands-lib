# Admissibility on an open subgroup of finite index

Lean module: `Langlands.Automorphic.PlaceComponentFiniteIndexAdmissibility`.

This module proves that the admissibility predicate
`Langlands.Automorphic.PlaceComponent.IsAdmissible` of
`Langlands.Automorphic.CuspidalArchimedeanPlaceComponent` passes from a topological group `K`
to an open subgroup `H` of finite index. That predicate asks, for every continuous matrix
representation `τ : K →* Matrix (Fin d) (Fin d) ℂ`, that the space
`intertwiners κ W d τ` of linear maps `T : (Fin d → ℂ) → V` with values in `W` and
`T (τ k *ᵥ x) = κ k (T x)` be finite-dimensional. Equivalently, for compact `K`, each
irreducible continuous representation of `K` occurs in `W` with finite multiplicity.

The argument is Frobenius reciprocity made explicit: an `H`-intertwiner from `τ` into `W`
gives a `K`-intertwiner from the representation of `K` induced from `τ`, injectively, and the
induced representation is again a continuous matrix representation, of size `m * d`.

## Setting

`K` is a group, `H : Subgroup K`, and `r : Fin m → K` is a family of right coset
representatives, expressed by the hypothesis

```
hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H
```

(every `x` lies in exactly one coset `H * r j`). `V` is a complex vector space, `κ` a
representation of `K` on `V`, and `W` a subspace stable under `κ`.

## Definitions (namespace `Langlands.Automorphic.PlaceComponent`)

* `extendByZero H τ : K → Matrix (Fin d) (Fin d) ℂ`: the matrix function `τ` on `H`, extended
  by `0` off `H`.
* `inducedMatrix r τ k : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ`: the block matrix whose
  `(i, j)` block is `extendByZero H τ (r i * k * (r j)⁻¹)`.
* `inducedMatrixBlockHom hr τ : K →* Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ`: the same
  function as a monoid homomorphism (the induced representation in block form).
* `inducedMatrixHom hr τ : K →* Matrix (Fin (m * d)) (Fin (m * d)) ℂ`: its reindexing along
  `finProdFinEquiv`.
* `inducedIntertwiner r κ T : (Fin (m * d) → ℂ) →ₗ[ℂ] V`, for `T : (Fin d → ℂ) →ₗ[ℂ] V`: the map
  `v ↦ ∑ᵢ κ (r i)⁻¹ (T vᵢ)`, where `vᵢ = fun a => v (finProdFinEquiv (i, a))` is the `i`-th
  block of coordinates of `v`.

## Results

* `extendByZero_of_mem`, `extendByZero_of_not_mem`, `extendByZero_mul` (multiplicativity on
  `H`), and `continuous_extendByZero`: for `H` open, `extendByZero H τ` is continuous when `τ`
  is (on `H` it agrees with `τ`; off `H` it vanishes on the open complement of the closed set
  `H`).
* `sum_extendByZero_mul`: under `hr`, `∑ⱼ τ̃ (r i k (r j)⁻¹) τ̃ (r j l (r i')⁻¹) =
  τ̃ (r i (k l) (r i')⁻¹)`, with `τ̃ = extendByZero H τ`; only the index `j` with
  `r i k (r j)⁻¹ ∈ H` contributes.
* `inducedMatrix_mul`, `inducedMatrix_one`: the block matrices form a representation (the
  identity uses that distinct representatives lie in distinct cosets).
* `inducedMatrixHom_apply`, `continuous_inducedMatrixHom`: the reindexed homomorphism, and its
  continuity for `H` open and `τ` continuous.
* `inducedIntertwiner_apply`, `inducedMatrixHom_mulVec_block`: the formulas for
  `inducedIntertwiner` and for the `i`-th coordinate block of `inducedMatrixHom hr τ k *ᵥ v`.
* `inducedIntertwiner_mem`: if `W` is `κ`-stable and `T ∈ intertwiners (κ.comp H.subtype) W d τ`,
  then `inducedIntertwiner r κ T ∈ intertwiners κ W (m * d) (inducedMatrixHom hr τ)`. In the
  sum `∑ᵢ ∑ⱼ κ (r i)⁻¹ T (τ̃ (r i k (r j)⁻¹) vⱼ)`, for each `j` exactly one `i` has
  `r i k (r j)⁻¹ ∈ H`, and that term equals `κ k (κ (r j)⁻¹ (T vⱼ))` by the `H`-equivariance
  of `T`.
* `inducedIntertwiner_injective`: under `hr`, `T ↦ inducedIntertwiner r κ T` is injective
  (evaluate at the vector supported in the block of the representative `j₀` of the coset of
  `1`; this gives `κ (r j₀)⁻¹ (T x)`).
* `isAdmissible_comp_subtype` (main theorem): if `K` is a topological group, `H` is open,
  `hr` holds, `W` is `κ`-stable and `IsAdmissible κ W`, then
  `IsAdmissible (κ.comp H.subtype) W`. For a continuous `τ` of `H`, the map
  `T ↦ inducedIntertwiner r κ T` is a linear injection of `intertwiners (κ.comp H.subtype) W d τ`
  into the finite-dimensional space `intertwiners κ W (m * d) (inducedMatrixHom hr τ)`.

## Archimedean form (namespace `Langlands.Archimedean`)

For a representation `π : G →* (E →L[ℂ] E)` of a topological group on a complex normed space
and a subgroup `K`, `Langlands.Archimedean.IsAdmissible π K` (module
`Langlands.Representation.Archimedean.SmoothVectors`) asks that every continuous matrix
representation of `K` have a finite-dimensional space of `K`-intertwiners into `E`.

* `IsAdmissible.mono`: if `H ≤ K` and `π` is admissible relative to `H`, it is admissible
  relative to `K` (a `K`-intertwiner from `τ` is an `H`-intertwiner from the restriction of `τ`).
* `isAdmissible_iff_placeComponent`: `IsAdmissible π K` is equivalent to
  `PlaceComponent.IsAdmissible` of the whole space `⊤` for the restriction of `π` to `K`, the two
  spaces of intertwiners being equal.
* `IsAdmissible.of_finiteIndex`: if `H ≤ K`, `H.subgroupOf K` is open in `K`, `r : Fin m → K`
  satisfies `∀ x : K, ∃! j, x * (r j)⁻¹ ∈ H.subgroupOf K`, and `π` is admissible relative to `K`,
  then `π` is admissible relative to `H`. This is `isAdmissible_comp_subtype` for the restriction
  of `π` to `K`, transported along `Subgroup.subgroupOfEquivOfLe : H.subgroupOf K ≃* H`.

## Source

The construction is the induced representation from a subgroup of finite index and the
corresponding half of Frobenius reciprocity, written with matrices; see for instance
J.-P. Serre, *Linear Representations of Finite Groups*, §3.3 and §7.2. The Lean proof follows
the explicit block-matrix route described above.
