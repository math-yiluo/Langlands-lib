# Transport of the Hecke action on fixed smooth vectors along an isomorphism of groups

Module `Langlands.Representation.Hecke.CornerActionTransport`.

Let `e : G ≃ₜ* H` be an isomorphism of topological groups, `μ` a Haar measure on `G` and `ν` a
Haar measure on `H` with `MeasurePreserving e μ ν`, and `K ≤ G`, `L ≤ H` compact open subgroups
with `x ∈ K ↔ e x ∈ L`. Let `ρ` be a representation of `G` on a complex vector space `V`, with
no smoothness assumption, and write `ρ ∘ e⁻¹` for the representation
`ρ.comp e.symm.toMonoidHom` of `H` on `V`. The smooth part `smoothPart ρ` is the restriction of
`ρ` to the vectors fixed by some open subgroup.

## Results

- `Hecke.mem_smoothVectors_of_comp_symm`, `Hecke.mem_smoothVectors_comp_symm`: a vector of `V`
  is smooth for `ρ ∘ e⁻¹` if and only if it is smooth for `ρ`.
- `Hecke.smoothPartCompSymmIntertwiner e ρ`: the identity of `V`, as an intertwining map from
  the restriction along `e` of the smooth part of `ρ ∘ e⁻¹` to the smooth part of `ρ`.
- `Hecke.exists_fixedVector_of_comp_symm`, `Hecke.exists_fixedVector_comp_symm`: a vector of `V`
  is a vector of the smooth part of `ρ ∘ e⁻¹` fixed by `L` if and only if it is a vector of the
  smooth part of `ρ` fixed by `K`.
- `Hecke.cornerAction_smoothPart_comp_symm`: let `y` be a vector of the smooth part of
  `ρ ∘ e⁻¹` fixed by `L` and `x` the same vector of `V`, as a vector of the smooth part of `ρ`
  fixed by `K`. For `h` in the Hecke algebra of `L` (for `ν`), the vectors `h · y` (action
  `Hecke.cornerAction` for `ν`, `L` and the smooth part of `ρ ∘ e⁻¹`) and `(e^* h) · x` (action
  for `μ`, `K` and the smooth part of `ρ`) of `V` are equal, where
  `e^* = Hecke.HeckeAlgebra.Corner.pullback e` is the pullback of the module
  `Langlands.Representation.Hecke.CornerTransport`.
- `Hecke.cornerCharacterOn_comp_symm`: let `W` be a subspace of `V` and `χ` a character of the
  Hecke algebra of `K`. If `W` contains a nonzero vector of the smooth part of `ρ` fixed by `K`
  and the Hecke algebra of `K` acts on all such vectors of `W` by `χ`, then `W` contains a
  nonzero vector of the smooth part of `ρ ∘ e⁻¹` fixed by `L` and the Hecke algebra of `L` acts
  on all such vectors of `W` by `χ ∘ e^*`.

## Proofs

A vector fixed by an open subgroup `M ≤ H` for `ρ ∘ e⁻¹` is fixed by the open subgroup
`e⁻¹(M) ≤ G` for `ρ`, and conversely; with `M = L` and `e⁻¹(L) = K` this gives the statements on
fixed vectors.

For the Hecke action, write `τ` for the smooth part of `ρ ∘ e⁻¹`. By
`Hecke.integratedAction_pullback`, the integrated operator of `h` on `τ` (for `ν`) is the
integrated operator of `e^* h` on `τ ∘ e` (for `μ`). The identity of `V` intertwines `τ ∘ e`
with the smooth part of `ρ`, because `ρ(e⁻¹(e(g))) = ρ(g)`, and intertwining maps commute with
integrated operators (`Hecke.integratedAction_intertwiner`). The last result follows by applying
this to the vectors of `W`.
