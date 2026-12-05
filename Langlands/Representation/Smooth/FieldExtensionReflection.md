# Reflection along field extensions

Let `π` be a representation over a field `k` and `L/k` a field extension. If its scalar
extension to `L` is smooth, `isSmooth_of_fieldExtension` shows that `π` is smooth. The open
subgroup fixing `1 ⊗ v` fixes `v` because the map `v ↦ 1 ⊗ v` is injective and equivariant.

`isAdmissible_of_fieldExtension` also descends admissibility. For every open subgroup `J`, the
scalar extension of the `J`-invariants injects into the `J`-invariants of the scalar extension.
The latter are finite-dimensional, so the former are finite-dimensional. Faithfully flat
descent of module finiteness then proves the claim over `k`.

`isIrreducible_of_fieldExtension` uses the inclusion-preserving extension of subrepresentations.
The extension respects the group action, preserves the bottom and top submodules, and reflects
equality of submodules by faithful flatness. This descends both nontriviality and the condition
that every subrepresentation is bottom or top. In a tower of fields,
`isIrreducible_baseChange_of_tower` uses the iterated tensor product equivalence and applies
this result from the top field to the middle field.

These are internal consequences of the Library's smooth and admissible representation
definitions and Mathlib's base change and faithfully flat descent of modules.
