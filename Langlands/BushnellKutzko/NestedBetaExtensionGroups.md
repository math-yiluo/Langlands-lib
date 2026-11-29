# Indices, conjugation bounds and intersections for nested simple strata

Module: `Langlands.BushnellKutzko.NestedBetaExtensionGroups`.

- `index_subgroupOf_eq_of_forall_mul`: if `U, P ≤ Γ`, every element of `Γ` is a product `u p`
  with `u ∈ U` and `p ∈ P`, and `Q ≤ P` with `P ∩ U ⊆ Q`, then `(Γ : P) = (U : Q ∩ U)`. The map
  `u (Q ∩ U) ↦ u P` of left coset spaces is a bijection. Here `Q ∩ U = P ∩ U`; when
  `Q = P ∩ U`, the identity reads `(Γ : P) = (U : Q)`.
- `LatticeChain.exists_conj_mem_unitFiltration`: for a lattice chain `𝔄`, a unit `y` and
  `k ≥ 1`, there is `m ≥ 1` with `y U^m(𝔄) y⁻¹ ⊆ U^k(𝔄)`. The elements `y` and `y⁻¹` lie in some
  steps `𝔓^a` and `𝔓^b` of the filtration (`radicalFiltration`), so `y (g - 1) y⁻¹` lies in
  `𝔓^{a + m + b}`.
- `intertwiningDomain_finiteIndex_of_le`: if `U^k(𝔄) ⊆ K ⊆ U¹(𝔄)` with `k ≥ 1`, then
  `y⁻¹ K y ∩ K` has finite index in `K` for every unit `y`. It contains `U^m(𝔄) ∩ K` for the `m`
  of the previous lemma.
- `mem_simpleJGroup_one_of_mem_simpleJ`: for a simple stratum of depth zero,
  `J(β, 𝔄) ∩ U¹(𝔄) ⊆ J¹(β, 𝔄)`. By the carrier clause of `simpleStratumGroupProperties`, an
  element of `J(β, 𝔄)` lies in the lattice `𝔍(β, 𝔄)`.

These facts are used without separate statement in Bushnell and Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), §5.1–§5.2.
