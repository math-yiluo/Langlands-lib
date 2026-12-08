# Adelic scalar extension of a finite algebra is a homeomorphism

## Overview

Let `K → L` be an extension of number fields and `A` a finite-dimensional `L`-algebra, which is also a `K`-algebra with `K → L → A` a scalar tower. The rings `𝔸_K ⊗_K A` and `𝔸_L ⊗_L A` carry their module topologies over `𝔸_K` and `𝔸_L`. This module shows that every ring isomorphism `Φ : 𝔸_K ⊗_K A ≃ 𝔸_L ⊗_L A` with `Φ(x ⊗ a) = ι(x) ⊗ a` is a homeomorphism, where `ι : 𝔸_K → 𝔸_L` is the adelic inclusion `adeleInclusion`. It also gives the induced isomorphism of topological groups on the unit groups. The comparisons `rationalTensorAdelesEquiv` (`𝔸_ℚ ⊗_ℚ A ≃ 𝔸_E ⊗_E A`) and `divisionTensorAdelesEquiv` (`𝔸_E ⊗_E A ≃ 𝔸_F ⊗_F A` for a CM extension `F/E`) have this form, by `rationalTensorAdelesEquiv_tmul` and `divisionTensorAdelesEquiv_tmul`.

## Setting

`K` and `L` are number fields with `[Algebra K L]` and `[FiniteDimensional K L]`. `A` is a ring with `[Algebra K A]`, `[Algebra L A]`, `[IsScalarTower K L A]` and `[FiniteDimensional L A]`. The topologies on `𝔸_K ⊗_K A` and `𝔸_L ⊗_L A` are instance arguments, required to be the module topologies (`IsModuleTopology`). The hypothesis `hΦ` on `Φ : 𝔸_K ⊗_K A ≃+* 𝔸_L ⊗_L A` is `∀ x a, Φ (x ⊗ₜ a) = adeleInclusion x ⊗ₜ a`.

## Results

- `adelicTensorSemilinearMap Φ hΦ`: `Φ` as a map semilinear over `adeleInclusion`, that is, `Φ (c • z) = adeleInclusion c • Φ z`.
- `continuous_adelicTensor Φ hΦ`: `Φ` is continuous.
- `continuous_adelicTensor_symm Φ hΦ`: `Φ.symm` is continuous.
- `adelicTensorHomeomorph Φ hΦ : 𝔸_K ⊗_K A ≃ₜ 𝔸_L ⊗_L A`: `Φ` as a homeomorphism.
- `adelicTensorUnitsEquiv Φ hΦ : (𝔸_K ⊗_K A)ˣ ≃ₜ* (𝔸_L ⊗_L A)ˣ`: the map of unit groups induced by `Φ`, as an isomorphism of topological groups, where unit groups carry the topology induced by `u ↦ (u, u⁻¹)`.
- `adelicTensorUnitsEquiv_val`: the value of the image of a unit `u` is `Φ u`.

## Proofs

**Continuity of `Φ`.** Semilinearity is checked on pure tensors: `Φ(c • (x ⊗ a)) = ι(cx) ⊗ a = ι(c) • (ι(x) ⊗ a)`, using that `ι` is a ring homomorphism, and extended by additivity (`TensorProduct.inductionOn`). The target is a topological module over `𝔸_L` with continuous addition (`IsModuleTopology.toContinuousSMul`, `IsModuleTopology.toContinuousAdd`), and `ι` is continuous (`continuous_adeleInclusion`). Mathlib's `IsModuleTopology.continuous_of_linearMapₛₗ` gives continuity of a semilinear map out of a module with the module topology.

**Continuity of `Φ⁻¹`.** Fix an `L`-basis `c` of `A` and a `K`-basis `d` of `L`. An element `w` of `𝔸_L ⊗_L A` is `∑_j y_j • (1 ⊗ c_j)`, with coordinates `y_j` in the basis `c.baseChange 𝔸_L`. These coordinates are continuous linear functionals for the module topology. Since `Φ⁻¹` is multiplicative and fixes `1 ⊗ c_j`, `Φ⁻¹(w) = ∑_j Φ⁻¹(y_j ⊗ 1) · (1 ⊗ c_j)`. Write `y ∈ 𝔸_L` as `∑_l d_l · ι(t_l(y))` with the trace-dual coordinates `t = adeleBasisEquiv K L d y` (`adeleBasisEquiv_symm_apply`). Moving `d_l` across the tensor sign gives `Φ⁻¹(y ⊗ 1) = ∑_l t_l(y) • (1 ⊗ d_l)`. This is continuous in `y` because `adeleBasisEquiv` is continuous (`continuous_adeleBasisEquiv`) and scalar multiplication is continuous. Multiplication on `𝔸_K ⊗_K A` is continuous because `A` is finite over `K` (`Module.Finite.trans`) and the module topology on a finite algebra over a topological ring makes it a topological ring (`IsModuleTopology.isTopologicalRing`).

**Units.** `Continuous.units_map` applied to `Φ` and `Φ⁻¹` gives continuity of the maps of unit groups.

## Origin

This is a standard fact: for a finite extension `L/K` of number fields, `𝔸_L = L ⊗_K 𝔸_K` as topological rings, so scalar extension of a finite-dimensional algebra to the adèles does not depend on the base field. It is derived here from the Library's adelic coordinates `adeleBasisEquiv` (`NumberFieldAdeleModuleTopology`) and Mathlib's module topology.
