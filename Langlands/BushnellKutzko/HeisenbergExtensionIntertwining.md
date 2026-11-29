# The centralizer intertwines the extended Heisenberg representation

This module proves Bushnell–Kutzko (1993), Proposition (5.1.19), printed pp. 164–165, for the
representations constructed in the module `HeisenbergInducedExtension`.

## Setting

Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the same element and `𝔓₁ ⊆ 𝔓₂`, with simple characters
`θᵢ` and representations `ηᵢ` of `J¹ᵢ` over them. Let `κ` be a representation of `U¹(𝔅₂) J¹₁`
extending `η₁` whose coinduction to `U¹(𝔄₂)` is equivalent to the coinduction of `η₂` from `J¹₂`.
The theorem uses the following properties of the `ηᵢ` from (5.1.1):

- `ηᵢ` is scalar by `θᵢ` on `H¹ᵢ`;
- every element of the centralizer `B^×` intertwines `η₂`;
- the self-intertwining of `η₁` lies in `J¹₁ B^× J¹₁`.

## The theorem

`centralizer_intertwines_heisenberg_extension` proves that every `x ∈ B^×` intertwines `κ`. The
proof follows the source:

1. `x` intertwines `η₂`, hence the coinduction of `η₂`, by the two-sided Mackey formula
   `intertwines_coind_coind_iff`. The same holds for the equivalent coinduction of `κ`.
2. The Mackey formula gives `γ₁, γ₂ ∈ U¹(𝔄₂)` such that `γ₁ x γ₂` intertwines `κ`. The restriction
   to `J¹₁` then intertwines `η₁`, so `γ₁ x γ₂ = j₁ c j₂` with `jᵢ ∈ J¹₁` and `c ∈ B^×`.
3. Then `c ∈ U¹(𝔄₂) x U¹(𝔄₂) ∩ B^×`. The published `relativeUnitDoubleCoset` (BK93 (1.6.1), as
   (5.1.20)) gives `c = u x v` with `u, v ∈ U¹(𝔅₂)`.
4. Thus `x = (u⁻¹ j₁⁻¹)(γ₁ x γ₂)(j₂⁻¹ v⁻¹)` with both outer factors in the domain of `κ`, and
   `intertwines_mul_mul_iff` concludes.

The Mackey formula needs the representations trivial on subgroups of finite index. For `η₂`
this is a deep unit group, by `exists_unitFiltration_heisenberg_trivial`. For `κ` it is a deep
unit group of `𝔄₂` inside `J¹₁`, where `κ` restricts to `η₁`.
