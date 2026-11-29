# Intertwining of a transported extension

Module: `Langlands.BushnellKutzko.NestedBetaExtensionIntertwining`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), proof of Proposition (5.2.7), printed p. 170 (PDF p. 182). The first
paragraph of that proof reduces the intertwining of `κ` by `B^×` to the case of the maximal order
"by (5.2.5)(ii)". The argument is spelled out in (5.2.12), printed p. 174.

## Statements

- Given a representation of `K ≤ G = Aut_F(V)` satisfying the
  open-kernel condition `IsSmoothRepresentation`, `exists_unitFiltration_trivial_of_smooth`
  finds `m ≥ 1` such that the representation is trivial on `K ∩ U^m(𝔄)` for any prescribed
  lattice chain `𝔄`.
- `eq_one_of_equiv`: a representation equivalent to one that is trivial at an element is trivial
  there.
- `centralizer_intertwines_nested_extension`. Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the same
  element `β`, with every lattice of the chain of `𝔄₁` a lattice of the chain of `𝔄₂`. Let `η₂` be
  a smooth representation of `J¹₂ = J¹(β, 𝔄₂)` whose self-intertwining lies in `J¹₂ B^× J¹₂`. Let
  `κ₁` be a smooth finite-dimensional representation of `J₁ = J(β, 𝔄₁)` intertwined by every
  element of `B^×`. Let `κ₂` be a finite-dimensional representation of `J₂` with `κ₂|J¹₂ ≅ η₂`
  such that, in `Γ = U(𝔅₂) U¹(𝔄₂)`, the representations induced from `κ₁|U(𝔅₂) J¹₁` and from
  `κ₂` are equivalent. Then every `y ∈ B^×` intertwines `κ₂`.

## Proof of the last statement

1. The two inducing subgroups have finite index in `Γ` because each contains a sufficiently deep
   unit group of `𝔄₂`, and the congruence quotients of `U(𝔄₂)` are finite. Smoothness of `κ₁`
   gives triviality of `κ₁|U(𝔅₂) J¹₁` on a subgroup of finite index. Smoothness of `η₂` gives
   the same for `κ₂` via `κ₂|J¹₂ ≅ η₂`, using a deep unit group contained in `J¹₂`. Two-sided
   Mackey theory (`intertwines_coind_coind_iff`) carries the intertwining by `y` of
   `κ₁|U(𝔅₂) J¹₁` to its induced representation. The induction equivalence and the same
   formula then give `z = γ₁ y γ₂` with `γᵢ ∈ Γ` that intertwines `κ₂`.
2. Then `z` intertwines `η₂`, so `z = j₁ c j₂` with `jᵢ ∈ J¹₂` and `c ∈ B^×`.
3. Write `γ₁ = u₁ v₁` and `γ₂ = v₂ u₂` with `uᵢ ∈ U(𝔅₂)` and `vᵢ ∈ U¹(𝔄₂)`. This is possible
   since `U(𝔅₂)` normalizes `U¹(𝔄₂)`. Then `u₁⁻¹ c u₂⁻¹` lies in `B^×` and in
   `U¹(𝔄₂) y U¹(𝔄₂)`.
4. By the published relative double coset statement (`relativeUnitDoubleCoset`, BK93 (1.6.1)),
   it lies in `U¹(𝔅₂) y U¹(𝔅₂)`. Hence `y ∈ J₂ z J₂`, and `y` intertwines `κ₂`.
