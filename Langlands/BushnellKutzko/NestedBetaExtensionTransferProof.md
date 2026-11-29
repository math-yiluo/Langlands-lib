# Transported `β`-extensions are `β`-extensions

Module: `Langlands.BushnellKutzko.NestedBetaExtensionTransferProof`.

`nestedBetaExtensionTransfer` proves `NestedBetaExtensionTransferStatement`, the nested-order
reduction in BK93 (5.2.7), printed pp. 170 and 174. A representation related to a `β`-extension
on the coarser chain by the given coinduction equivalence is again a `β`-extension, provided
that it restricts to the prescribed Heisenberg representation on the finer chain. No order
is required to be maximal.

## Proof

`heisenbergRepresentation_of`, applied to `simpleCharacterPairing`,
`simpleCharacterIntertwining` and `simpleStratumGroupProperties`, supplies BK93 (5.1.1).
The proof `nestedBetaExtensionTransfer_of_heisenberg` uses its clause
`I_G(η₂) = J¹₂ B^× J¹₂` for the representation `η₂` on the finer chain.

- `κ₂` is finite-dimensional because it restricts to `η₂` up to equivalence.
- `κ₂` is smooth: `η₂` is trivial on `U^k(𝔄₂)` for large `k`, and for large `k` this group lies
  in `J¹(β, 𝔄₂)` (published group properties).
- Its restriction to `J¹(β, 𝔄₂)` is the given equivalence.
- Intertwining by every element of `B^×` is `centralizer_intertwines_nested_extension`, applied
  with the smoothness and intertwining of the `β`-extension `κ₁`.
