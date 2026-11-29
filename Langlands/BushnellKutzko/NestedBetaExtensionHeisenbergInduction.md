# Transporting a `β`-extension along nested orders

Module: `Langlands.BushnellKutzko.NestedBetaExtensionHeisenbergInduction`.

`nestedBetaExtensionInduction_via_heisenberg` proves `NestedBetaExtensionInductionStatement`, the existence
with properties (i) and (iii) in BK93 (5.2.5), printed p. 169, for nested orders. Here the
coarser order need not be maximal, and the input representation is assumed to be a `β`-extension.
The conclusion is an extension of the Heisenberg representation on the finer chain with the
prescribed coinduction equivalence.

## Proof

`nestedBetaExtensionInduction_of_heisenberg` uses `HeisenbergRepresentationStatement`
(BK93 (5.1.1)) at five universe instances, each supplied by `heisenbergRepresentation_of`
from `simpleCharacterPairing`, `simpleCharacterIntertwining` and `simpleStratumGroupProperties`:
- for the properties of `η₁` and of `η₂`;
- for the uniqueness of the representation over `θ₁` on spaces induced from `η₂`;
- for the uniqueness over `θ₂` on spaces in the universe of `V`;
- for the uniqueness over `θ₂` on spaces induced from `κ₁`.

Besides uniqueness, the Heisenberg statement gives the scalar restriction to `H¹ᵢ`, the
degree formula `(dim ηᵢ)² = (J¹ᵢ : H¹ᵢ)`, and the intertwining support `J¹ᵢ B^× J¹ᵢ` for each
`ηᵢ`. Irreducibility of `η₁` comes from `IsHeisenbergRepresentation`. The formula of BK93
(5.1.8) (`heisenbergIntertwiningDimension`) gives one-dimensional `y`-intertwining spaces
of `η₁` for `y ∈ B^×`.

The agreement of `θ₁` and `θ₂` on `H¹₁ ∩ H¹₂` is rewritten pointwise. The `β`-extension `κ₁`
gives the equivalence `κ₁|J¹₁ ≅ η₁` and the intertwining by `B^×`. The conclusion is then
`exists_nested_extension_inducing` of `NestedBetaExtension`.
