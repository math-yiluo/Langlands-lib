# Transporting an extension along an equivalence of coinduced representations

Module: `Langlands.BushnellKutzko.BetaExtensionCoinductionTransfer`.

This module contains the two abstract steps of the proof of Bushnell and Kutzko, *The admissible
dual of GL(N) via compact open subgroups* (1993), Proposition (5.2.5), printed pp. 169–170, for
nested orders.

## Restriction of an intertwined extension

`nonempty_equiv_of_intertwined_extensions`: let `J₁ ≤ Q ≤ K₁` be subgroups with `Q` normalizing
`J₁`, and let `η₁` be an irreducible representation of `J₁` whose intertwining spaces have
dimension one wherever they are nonzero. Let `κ₁` be a representation of `K₁` with
`κ₁|J₁ ≅ η₁`, and `ηQ` a representation of `Q` with `ηQ|J₁ = η₁`. Suppose that every element of
a subgroup `B` intertwines both `κ₁` and `ηQ`. Suppose further that every character `χ` of `Q`
trivial on `J₁` with `χ(y x y⁻¹) = χ(x)` whenever `y ∈ B` and `x, y x y⁻¹ ∈ Q` is trivial. Then
`κ₁|Q ≅ ηQ`.

The proof:
- Transport `κ₁|Q` to the space of `η₁`. By `exists_character_twist` it is `χ ⊗ ηQ` for a
  character `χ` trivial on `J₁`.
- For `y ∈ B`, intertwiners of `κ₁` and of `ηQ` at `y` restrict to nonzero intertwiners of `η₁`.
  These are proportional, since the space has dimension one.
- Comparing the two intertwining relations at `x ∈ Q` with `y x y⁻¹ ∈ Q` gives
  `χ(y x y⁻¹) = χ(x)`. So `χ` is trivial and `κ₁|Q ≅ ηQ`.

In the source, `κ₁ = κ_M` and the comparison is `κ_M | U¹(𝔅) J¹_M = η̂_M`, from (5.2.4) and
(5.1.18). Here `κ₁` is any representation with these properties. The character hypothesis is
proved separately for simple strata.

## Extracting the second extension

`exists_extension_of_coind_equiv`: let `P, U ≤ Γ` with every element of `Γ` a product `p u`, and
`Q = P ∩ U`. Let `J₂ ≤ U` and `J₂ ≤ K₂ ≤ Γ`, and let `P` and `K₂` have finite index in `Γ`. Let
`σ` be a representation of `P` on a finite-dimensional space with `σ|Q ≅ ηQ`, and let `η₂` be a
representation of `J₂` on a finite-dimensional space whose coinduction to `U` is equivalent to
that of `ηQ`. Suppose the intertwining of `η₂` inside `Γ` lies in `K₂` and
`dim σ · (Γ : P) = (Γ : K₂) · dim η₂`. Then `η₂` extends on its own space to `κ₂` on `K₂`, and
the coinductions of `σ` and of `κ₂` to `Γ` are equivalent.

The proof:
- By `coindRestrictEquiv`, the coinduction of `σ` to `Γ`, restricted to `U`, is equivalent to the
  coinduction of `σ|Q ≅ ηQ`, hence to that of `η₂`.
- `exists_split_of_equiv_coindOfLe` then gives `η₂` as a direct summand on `J₂`.
- `extensionFromInducedDegree` gives `κ₂` and the equivalence.
