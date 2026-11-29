# Transporting a `β`-extension along nested orders: the reduction

Module: `Langlands.BushnellKutzko.NestedBetaExtensionInductionReduction`.

This module derives the conclusion of `NestedBetaExtensionInductionStatement` (Bushnell and Kutzko,
*The admissible dual of GL(N) via compact open subgroups* (1993), Proposition (5.2.5), printed
pp. 169–170, existence and (iii), for nested orders) for given data from two further inputs.

## Heisenberg facts

`heisenberg_facts` collects, for a representation `η` of `J¹(β, 𝔄)` lying over a simple
character `θ`, the consequences of BK93 (5.1.1) used here. They come from
`heisenbergRepresentation_of` applied to the proved statements `simpleCharacterPairing`,
`simpleCharacterIntertwining` and `simpleStratumGroupProperties`:
- `η` acts on `H¹(β, 𝔄)` through the scalars `θ`;
- `H¹` has finite index in `J¹`;
- every element intertwining `η` lies in `J¹ B^× J¹`, and every element of `B^×` intertwines
  `η`;
- the trace of `η` vanishes off `H¹` (`character_eq_zero_of_scalar_index`).

## The reduction

`nestedBetaExtensionInduction_of_degree_of_triviality` takes the data of
`NestedBetaExtensionInductionStatement` and two further hypotheses:
- `hdeg`: the degree formula
  `dim η₁ · (U¹(𝔄₂) : U¹(𝔅₂) J¹₁) = dim η₂ · (U¹(𝔄₂) : J¹₂)`, which is the conclusion of
  `NestedHeisenbergDegreeStatement` (BK93 (5.1.17)) for these data;
- `htriv`: every character `χ` of `Q = U¹(𝔅₂) J¹₁` trivial on `J¹₁` with `χ(y x y⁻¹) = χ(x)`
  whenever `y ∈ B^×` and `x, y x y⁻¹ ∈ Q` is trivial.

Here `J¹ᵢ = J¹(β, 𝔄ᵢ)`, `U¹(𝔅₂) = B^× ∩ U¹(𝔄₂)`, and `U¹(𝔅₂) J¹₁` is the subgroup they generate.
From these the theorem proves the existence of `κ₂` and the equivalence of coinduced
representations of the statement. With
`U = U¹(𝔄₂)`, `P = U(𝔅₂) J¹₁` and `Γ = U(𝔅₂) U¹(𝔄₂)`, the steps are:
1. `exists_extension_coind_equiv` (BK93 (5.1.14), (5.1.19)) with `J₁ = J¹₁`, `H₁ = H¹₁`,
   `J₂ = J¹₂`, `H₂ = H¹₂`, `B = B^×` and `UB = U¹(𝔅₂)` gives an extension `ηQ` of `η₁` to `Q`.
   It is intertwined by `B^×`, and its coinduction to `U` is equivalent to that of `η₂`. The
   hypotheses are checked as follows:
   - the deep normal subgroup is `N = J¹₁ ∩ U^m(𝔄₂)` with `m` large, which lies in `H¹₁` and acts
     trivially by `simpleCharacter_trivial_on_deep_units`;
   - the finite indices come from `exists_unitFiltration_le_simpleJGroup_of_refinement` and
     `intertwiningDomain_finiteIndex_of_le`;
   - the double cosets come from `relativeUnitDoubleCoset` (BK93 (1.6.1)).
2. `nonempty_equiv_of_intertwined_extensions` identifies `κ₁ | Q` with `ηQ`, using
   `heisenberg_intertwining_finrank_eq_one` (BK93 (5.1.8)), the intertwining of `κ₁` by `B^×`
   (`IsBetaExtension`) and `htriv`.
3. `exists_extension_of_coind_equiv` with `K₂ = J(β, 𝔄₂)` gives `κ₂` and the equivalence of the
   representations of `Γ` coinduced from `κ₁ | P` and from `κ₂`. This uses:
   - `Γ = P U` with `P ∩ U = Q` (`exists_mul_of_mem_sup_simpleJGroup`,
     `coe_relativeUnitFiltration_sup_unitFiltration_one`);
   - the intertwining of `η₂` inside `Γ`, which lies in `J(β, 𝔄₂)` because `B^× ∩ Γ = U(𝔅₂)`;
   - the indices `(Γ : P) = (U : Q)` and `(Γ : J(β, 𝔄₂)) = (U : J¹₂)`
     (`index_subgroupOf_eq_of_forall_mul`, `mem_simpleJGroup_one_of_mem_simpleJ`), which turn
     `hdeg` into the required degree equation.

## The reduction to the degree formula

`nestedBetaExtensionInduction_of_degree` proves `NestedBetaExtensionInductionStatement` from
`NestedHeisenbergDegreeStatement`, at the same universes for the field, the vector space and the
two Heisenberg spaces. It supplies `htriv` by `nested_character_eq_one` (module
`NestedCharacterTriviality`) and `hdeg` by the degree statement.

## Inclusions

The subgroup inclusions used for the coinductions are proved by
`relativeUnitFiltration_sup_simpleJGroup_le_simpleJ`,
`relativeUnitFiltration_sup_simpleJGroup_le_sup_unitFiltration` and
`simpleJ_le_relativeUnitFiltration_sup`. Any other proofs of the same inclusions give the same
coinduced representations.
