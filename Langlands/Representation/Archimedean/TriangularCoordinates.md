# Haar measure on the upper triangular group of `GL_n(F)`, `F = ℝ, ℂ`

Module `Langlands.Representation.Archimedean.TriangularCoordinates`, namespace
`Langlands.Archimedean.TriangularCoordinates`, for an `RCLike` field `F`.

- `triangularCoordinates F n : (Fin n → Fˣ) × U ≃ₜ B` is the homeomorphism
  `(d, u) ↦ diag(d) u` from the diagonal units times the upper unipotent group
  `upperUnipotent n F` onto the upper triangular group `upperTriangularSubgroup n F`
  (`triangularCoordinates_apply`). Its inverse reads the diagonal of a triangular matrix
  (`Langlands.Global.RankinSelbergGlobal.GaugeDescent.triangularDiagonal`).
- `triangularCoordinates_map_isHaar`: with the Borel σ-algebras, for s-finite Haar measures `μD`
  on the diagonal units `(Fˣ)^n` and `μU` on `U`, the image of `μD ⊗ μU` under
  `triangularCoordinates F n` is a left Haar measure on `B`. Left translation by
  `diag(d₀) u₀` acts on the coordinates by `(d, u) ↦ (d₀ d, (diag d)⁻¹ u₀ diag(d) u)`, a
  skew product: the second coordinate moves by a left translation of `U` that depends on the
  first.

The module follows the complex construction of
`Langlands.Representation.GodementJacquet.ComplexTriangularHaar` and states it for every
`RCLike` field.
