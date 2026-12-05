# Coefficients of `U(n - 1, 1) × ∏ U(n)` with a factor at the distinguished place

Module `Langlands.Shimura.Unitary.HarrisUnitaryFactorTensorCohomology`, namespace
`Langlands.Shimura`. It builds on the module `HarrisUnitaryFactorCohomology`.

The pair `harrisUnitaryPair n I d` belongs to the real unitary group of Harris's signature,
with Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` and compact group `K₀,∞ = harrisUnitaryK n I d`. The pair
`harrisUnitaryPair n Unit ()` belongs to the factor at the distinguished index `d` alone, with
compact group `K₁ = harrisUnitaryK n Unit ()`.

Matrix sizes. The definitions and theorems of this module hold for every `n : ℕ`, as do those
of `HarrisUnitaryFactorCohomology`. For `n ≥ 1` the real group is
`U(n - 1, 1) × ∏_{i ≠ d} U(n)`, the factor at `d` is `U(n - 1, 1)` and `K₁ = U(n - 1) × U(1)`.
The factor at `d` is noncompact for `n ≥ 2`. For `n = 1` it is `U(0, 1) ≅ U(1)`, which is
compact. At `n = 0` the matrix rings on `Fin 0` have one element, so all the groups are trivial
and the Lie algebras are zero (the convention of `HarrisUnitaryArchimedeanPair.md`). The names
`U(n - 1, 1)` and `U(n - 1) × U(1)` below refer to `n ≥ 1`.

The module `HarrisUnitaryFactorCohomology` proves (`harrisFactorCohomologyEquiv`) that for any
compatible module `V` of the product pair,
\[
H^q\Big(\prod_{i\in I}\mathfrak{gl}_n(\mathbb C), K_{0,\infty}; V\Big) \;\cong\;
H^q(\mathfrak{gl}_n(\mathbb C), K_1; V_0),
\]
where `V₀ = harrisFactorVectors n d ρ π` is the subspace on which the factors away from `d` act
trivially: `ρ(k) v = v` when `k` has component `1` at `d`, and `π(X) v = 0` when `X` has
component `0` at `d`.

This module treats coefficients of the form `A ⊗ B`, where `A` is a module of the product pair
and `B` is a module of the one-factor pair, on which the product acts through its component at
`d`. Then `(A ⊗ B)₀ = A₀ ⊗ B`. The cohomology of the product pair with coefficients in `A ⊗ B`
is therefore the cohomology of the one-factor pair with coefficients in `A₀ ⊗ B`.

In Clozel's archimedean argument, Proposition 4.11(ii) of Clozel (1991), printed p. 129, the
coefficients at the real places are tensor products `τ_v ⊗ ξ_v`. For Harris's group, the
coefficient system at the distinguished place is a representation of the factor at `d`
(`U(n - 1, 1)`, noncompact for `n ≥ 2`). This module applies when that representation is split
off as the factor `B` and the remaining factors of the coefficients are kept in `A`. Clozel's Euler–Poincaré argument for `U(p, q)`
(Lemme 3.9 and Corollaire 3.11, printed p. 118) is then an argument about the one-factor pair.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`. Printed p. 129,
  Proposition 4.11(ii), as the use above.

The statements are elementary and are not taken from Clozel's paper. The proofs are
self-contained, given the Library's relative cohomology (`HarishChandraPair`,
`RelativeLieCohomology`, `RelativeCohomologyMaps`) and the module
`HarrisUnitaryFactorCohomology`.

## The coefficient module `A ⊗ B`

Let `(ρ_A, π_A)` be a module of `harrisUnitaryPair n I d` and `(τ_K, τ)` a module of
`harrisUnitaryPair n Unit ()`.

- `harrisFactorTensorK n d ρ_A τ_K` is the representation `k ↦ ρ_A(k) ⊗ τ_K(k_d)` of `K₀,∞`
  on `A ⊗ B`, the tensor product (`Representation.tprod`) of `ρ_A` with `τ_K` composed with
  `harrisFactorKProjection`.
- `harrisFactorTensorLie n d π_A τ` is the Lie algebra action
  `X ↦ π_A(X) ⊗ 1 + 1 ⊗ τ(X_d)` (`lieTensorRepresentation` of `π_A` and `τ` composed with
  `harrisFactorLieProjection`).
- `harrisFactorTensor_hcov`: if both modules satisfy the compatibility
  `ρ(k)(π(X) v) = π(Ad(k) X)(ρ(k) v)`, so does `A ⊗ B`. On a pure tensor this is the
  compatibility of each factor, with `(Ad(k) X)_d = Ad(k_d) X_d`
  (`harrisFactorLieProjection_ad`).
- `equivFinsuppOfBasisRight_rTensor` is a general lemma on complex tensor products. In the
  coordinates `M ⊗ N ≅ (ι →₀ M)` given by a basis of `N` (`TensorProduct.equivFinsuppOfBasisRight`),
  the map `f ⊗ 1` acts by `f` on each coordinate.

## The identification `A₀ ⊗ B = (A ⊗ B)₀`

- `harrisFactorTensorVectorsMap` is the map `A₀ ⊗ B → (A ⊗ B)₀`, `a ⊗ b ↦ a ⊗ b`, that is,
  the inclusion `A₀ → A` tensored with `B`, with codomain restricted to `(A ⊗ B)₀`. On a pure
  tensor `a ⊗ b` with `a ∈ A₀`: if `k` has component `1` at `d`, then `τ_K(k_d) = 1` and
  `ρ_A(k) a = a`. If `X` has component `0` at `d`, then `τ(X_d) = 0` and `π_A(X) a = 0`.
- `harrisFactorTensorVectorsMap_injective`: a complex vector space is flat, so tensoring the
  injective inclusion `A₀ → A` with `B` is injective.
- `harrisFactorTensorVectorsMap_surjective`: choose a basis `(b_j)` of `B` and write
  `t = ∑_j t_j ⊗ b_j` with `t_j ∈ A`. If `k` has component `1` at `d`, the action of `k` on
  `A ⊗ B` is `ρ_A(k) ⊗ 1`, so it acts on each coordinate `t_j` by `ρ_A(k)`. If `X` has
  component `0` at `d`, the action of `X` is `π_A(X) ⊗ 1`, so it acts on each coordinate by
  `π_A(X)`. Hence `t ∈ (A ⊗ B)₀` forces every `t_j ∈ A₀`, and `t` is the image of
  `∑_j t_j ⊗ b_j ∈ A₀ ⊗ B`.
- `harrisFactorTensorVectorsIntertwiner` is this map as a coefficient intertwiner of modules of
  `harrisUnitaryPair n Unit ()`. On the source, `K₁` and `𝔤𝔩_n(ℂ)` act on `A₀ ⊗ B`
  through `harrisFactorVectorsUnitK` and `harrisFactorVectorsUnitLie` on `A₀` and through
  `τ_K`, `τ` on `B`. On the target they act on `(A ⊗ B)₀` through the inclusions. The two
  agree because projection after inclusion is the identity
  (`harrisFactorKProjection_inclusion`, `harrisFactorLieProjection_inclusion`).

The simp lemmas `harrisFactorVectorsUnitK_apply_coe` and `harrisFactorVectorsUnitLie_apply_coe`
compute the actions of the one-factor pair on `A₀` through the inclusions.

## The cohomology equivalence

Assume the compatibility `hcovA` for `(ρ_A, π_A)` and `hcovτ` for `(τ_K, τ)`.
`harrisFactorTensorCohomologyEquiv n d hcovA hcovτ q` is a linear isomorphism between

- `(harrisUnitaryPair n Unit ()).tensorCohomology (harrisFactorVectorsUnitK n d hcovA)
  (harrisFactorVectorsUnitLie n d hcovA) τ_K τ q`, the relative cohomology of the one-factor
  pair (the pair of `U(n - 1, 1)` for `n ≥ 1`) with coefficients in `A₀ ⊗ B`, and
- `(harrisUnitaryPair n I d).cohomology (harrisFactorTensorK n d ρ_A τ_K)
  (harrisFactorTensorLie n d π_A τ) q`, the relative cohomology of the product pair with
  coefficients in `A ⊗ B`,

for every `n : ℕ` and every degree `q`. It is the composite of two isomorphisms.

1. `cohomologyEquivOfValues` (module `HarrisUnitaryFactorCohomology`), applied to
   `harrisFactorTensorVectorsIntertwiner`, identifies `H^q` of the one-factor pair with
   coefficients in `A₀ ⊗ B` with `H^q` of the one-factor pair with coefficients in
   `(A ⊗ B)₀`. The intertwiner is injective and surjective, so every cochain value lies in its
   image.
2. `harrisFactorCohomologyEquiv`, applied to `A ⊗ B` with the compatibility
   `harrisFactorTensor_hcov`, identifies the latter with `H^q` of the product pair with
   coefficients in `A ⊗ B`.

`nontrivial_cohomology_iff_harrisFactorTensor` states the consequence that `H^q` of the product
pair with coefficients in `A ⊗ B` is nontrivial exactly when `H^q` of the one-factor pair with
coefficients in `A₀ ⊗ B` is.

## Scope

No finiteness, admissibility or irreducibility is assumed of `A` or `B`. The module does not
split a given coefficient system of the product group into a factor at `d` and a factor of the
compact places, and it does not compute `A₀` for a particular `A`.
