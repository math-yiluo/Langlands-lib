# The Galois embedding of a finite separable extension is an open embedding

Module `Langlands.Correspondence.Laumon.GaloisTransportTopology`, namespace
`Langlands.Henniart.Laumon`.

## Setting

`KY / KX` is a field extension, `ΩX` an extension of `KX`, `ΩY` an extension of `KY`, and
`τ : ΩY ≃+* ΩX` a ring isomorphism with `τ(a) = a` for `a ∈ KX` (`hτ`). The Galois groups carry
their Krull topologies. `galoisTransportHom τ hτ : Gal(ΩY/KY) →* Gal(ΩX/KX)`, `σ ↦ τ σ τ⁻¹`, is
defined in `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`, together with
`galoisTransportField τ hτ = τ(KY)` and `range_galoisTransportHom`: its range is the fixing
subgroup of `τ(KY)`.

## Statements

- `finiteDimensional_galoisTransportField` (instance): `τ(KY)` is finite over `KX` when `KY` is.
- `isOpen_range_galoisTransportHom`: for `KY / KX` finite, the range of
  `galoisTransportHom τ hτ` is open in `Gal(ΩX/KX)`.
- `rangeInverse_galoisTransportHom_apply`: the inverse of `galoisTransportHom τ hτ` on its range
  (`Langlands.InductionAlong.rangeInverse`) sends `ρ` to `y ↦ τ⁻¹ (ρ (τ y))`.
- `continuous_rangeInverse_galoisTransportHom`: for `ΩX / KX` algebraic, this inverse is
  continuous.

These are the topological facts used to induce continuous representations along
`galoisTransportHom τ hτ`, the inclusion of Galois groups in Serre, *Local Fields*, VI §2,
Proposition 4. The formulation and the
proofs are derived from Mathlib's Krull topology (`krullTopology_mem_nhds_one_iff`,
`IntermediateField.fixingSubgroup_isOpen`).

## Proofs

- The isomorphism `KY ≅ τ(KY)` (`AlgEquiv.ofInjectiveField`) transports finite-dimensionality,
  and the fixing subgroup of a finite extension is open.
- The formula for the inverse: `galoisTransportHom` of the inverse is `ρ`, so
  `τ⁻¹ (ρ (τ y)) = τ⁻¹ (τ (σ (τ⁻¹ (τ y)))) = σ y`.
- Continuity: the inverse is a group homomorphism, so continuity at the identity suffices. A
  neighbourhood of the identity in `Gal(ΩY/KY)` contains the fixing subgroup of a finite
  extension `E` of `KY`; `E` is generated over `KY` by a finite set `t` (its underlying
  subalgebra is finitely generated as a module). The field `E'` generated over `KX` by `τ(t)` is
  finite over `KX`, since `ΩX / KX` is algebraic, so its fixing subgroup is open. If `ρ` in the
  range fixes `E'`, then `τ⁻¹ ρ τ` fixes `t`, hence fixes the field `E` they generate over `KY`
  (induction on `IntermediateField.adjoin`).
