# Density of smooth compactly supported families on the relative parameters

`relativeSmoothCompactFamily_dense` proves clause 1 of `RelativeSpectralTransformStatement`.
Consider the Weyl-compatible families on the relative parameters `i(𝔞_{M i}^G)^*`
(`relativeSymmetricFamilySpace`). Among them, the smooth compactly supported ones
(`IsRelativeSmoothCompactFamily`) span a dense subspace. The hypotheses are those of the
statement: adapted charts, measure-preserving `τ`, and imaginary intertwining operators `Mop`.
This is the relative form of the density in Arthur 2005, §7, and Getz–Hahn 2024, §10.5.
Here the parameters run over `i(𝔞_M^G)^*` instead of `i𝔞_P^*`.

## Generic lemmas

- `integral_norm_sq_smul_spectralMeasure_pos`: a continuous compactly supported function that
  is nonzero at some point has positive `L²` norm for every nonzero finite multiple of
  `spectralMeasure`.
- `topologicalClosure_span_eq_top_of_orthogonal`: in a complete subspace `L` of an inner product
  space, take a set `T ⊆ L` such that only `0` is orthogonal to all of `T`. Then `T` spans a
  dense subspace of `L`.
- `inner_self_eq_zero_of_dense`: if `T ⊆ L` spans a dense subspace and `x ∈ L` is orthogonal to
  all of `T`, then `⟪x, x⟫ = 0`.

## Proof of the density

The space of Weyl-compatible families is complete (`completeSpace_relativeSymmetricFamilySpace`).
By `topologicalClosure_span_eq_top_of_orthogonal` it suffices to show the following: a family
`Ψ` orthogonal to all smooth compactly supported families is `0`.

Take the bump `b = spectralBump nG` on the coordinates of `𝔞_G^*` and form the lift
`L_b Ψ`, `(L_b Ψ)_i(x) = b(z) • Ψ_i(y)` for the chart coordinates `(y, z)` of `x`
(`relativeFamilyLift`). By `relativeFamilyLift_mem_symmetricFamilySpace` the lift lies in
Arthur's space `symmetricFamilySpace`. Arthur's transform `spectralTransform` needs the Weyl
maps on the coordinates of `𝔞_{P i}^*` to preserve Lebesgue measure. In adapted charts this
follows from the same property of the `τ i i' t` (`relativeChart_weyl_measurePreserving`).

Let `Φ` be a smooth compactly supported family in Arthur's space. Almost every slice
`y ↦ Φ_i(χ_i⁻¹(y, z))` is a smooth compactly supported family on the relative parameters
(`ae_relativeSlice_isRelativeSmoothCompactFamily`). It is Weyl compatible
(`ae_relativeSlice_mem_relativeSymmetricFamilySpace`), so it is orthogonal to `Ψ`. By
`inner_relativeFamilyLift_eq_zero_of_slices`, `Φ` is orthogonal to `L_b Ψ`.

Arthur's smooth compactly supported families are dense in `symmetricFamilySpace` (the first
clause of `spectralTransform`). So `⟪L_b Ψ, L_b Ψ⟫ = 0` by `inner_self_eq_zero_of_dense`. By
`inner_relativeFamilyLift` this inner product is `∫ ‖b‖² d(κ⁻¹ • spectralMeasure nG)` times
`⟪Ψ, Ψ⟫`. The first factor is positive by `integral_norm_sq_smul_spectralMeasure_pos`
(`b(0) = 1`). Hence `Ψ = 0`.
