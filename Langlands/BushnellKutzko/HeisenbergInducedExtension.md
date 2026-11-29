# Extending a Heisenberg representation by the units of a smaller order

This module proves the existence part of Bushnell–Kutzko (1993), Propositions (5.1.14)–(5.1.16),
printed pp. 163–164. These three propositions are one statement for a pair of orders, and the
source proves only the first.

## Setting

Let `[𝔄₁, n₁, 0, β]` and `[𝔄₂, n₂, 0, β]` be simple strata with the same element, with
`𝔄₂ ⊆ 𝔄₁` and `𝔓₁ ⊆ 𝔓₂`. Then `J¹₁ = J¹(β, 𝔄₁) ⊆ U¹(𝔄₁) ⊆ U¹(𝔄₂)`, and `U¹(𝔅₂) = B^× ∩ U¹(𝔄₂)`
normalizes `J¹₁`. Let `θ₂` be a simple character and `θ₁` a character of `H¹₁` agreeing with
`θ₂` on `H¹₁ ∩ H¹₂`, as the transfer of (3.6.1) provides. Let `ηᵢ` be finite-dimensional
representations of `J¹ᵢ` with the following properties.

## Inputs from (5.1.1)

The theorem takes as hypotheses the properties of the `ηᵢ` given by Bushnell–Kutzko (5.1.1):

- uniqueness of the representations over `θ₁` and over `θ₂`;
- `η₂` is scalar by `θ₂` on `H¹₂`;
- `(dim ηᵢ)² = (J¹ᵢ : H¹ᵢ)`;
- the self-intertwining of `η₁` in `G` is `J¹₁ B^× J¹₁`.

## Lemmas

- `mem_relativeUnitFiltration_sup_of_mem_mul`: an element of `U¹(𝔄)` lying in `J B^× J`, for a
  subgroup `J ⊆ U¹(𝔄)`, lies in `U¹(𝔅) ⊔ J`.
- `intertwines_character_heisenberg_one`: a character of a subgroup agreeing with `θ` on its
  intersection with `H¹` is intertwined with `η` at the identity. This is a corollary of
  `exists_heisenberg_eigenvector_of_agree`.
- `exists_unitFiltration_heisenberg_trivial`: `η` is trivial on a deep unit group inside `H¹`.
- `unitFiltration_subgroupOf_unitFiltration_normal` gives normality of
  `U^k(𝔄) ∩ U^m(𝔄)` in `U^m(𝔄)`.
- In `heisenberg_equiv_of_coind_summand`, a finite-dimensional representation is coinduced
  from a subgroup of finite index in `U¹(𝔄₂)`. If the coinduction is trivial on a deep unit
  group, an irreducible summand of its restriction to `J¹₁` that receives `θ₁` is a
  Heisenberg representation over `θ₁`. The uniqueness premise gives the equivalence with `η₁`.

## The theorem

`exists_heisenberg_extension_of_inducing` produces a representation `κ` of `U¹(𝔅₂) ⊔ J¹₁` on the
space of `η₁` that restricts to `η₁` on `J¹₁`. Its coinduction to `U¹(𝔄₂)` is equivalent to the
coinduction of `η₂` from `J¹₂`.

The proof works inside the group `Γ = U¹(𝔄₂)` and applies `exists_extension_of_inducing_comparison`
with `H = J¹₁`, `A = U¹(𝔅₂) J¹₁`, `P = J¹₂` and the character `θ₁` of `L = H¹₁`. This follows the
argument of the source:

- `θ₁` occurs in the coinduction of `η₂`. Its intertwining with `η₂` at the identity is supplied
  by the transfer agreement.
- The coinduction is semisimple on `J¹₁`, since it is trivial on a deep unit group.
- Every summand receiving `θ₁` is equivalent to `η₁`.
- The self-intertwining of `η₁` inside `U¹(𝔄₂)` lies in `U¹(𝔅₂) J¹₁`.
- The degrees satisfy (5.1.17), by `relIndex_simpleJGroup_mul_dimension_eq`.

`intertwines_toAmbient_iff` moves intertwining between `Γ` and `G`. The resulting
representation of the subgroup of `Γ` is transported back to `U¹(𝔅₂) ⊔ J¹₁ ≤ G`.

The uniqueness part of (5.1.14) is not stated in this module.
