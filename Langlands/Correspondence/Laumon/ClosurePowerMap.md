# Extending the power map of the end field to the algebraic closure

The module `Langlands.Correspondence.Laumon.ClosurePowerMap` extends the power map
`endPowerMap κ N` (`t ↦ t ^ N`) of the end field to `Ω̄ = AlgebraicClosure (endGenericClosure κ)`.

- `isAlgebraic_endField_algebraicClosure`: `Ω̄` is algebraic over the end field.
- `TwistedEndClosure κ N`: `Ω̄` with the end field acting through `endPowerMap κ N`.
- `closurePowerMap κ N : Ω̄ →+* Ω̄`: an embedding over this twisted action (`IsAlgClosed.lift`), so
  that `closurePowerMap_algebraMap`: `ĵ (z) = endPowerMap κ N z` on the end field; it fixes the
  constants (`closurePowerMap_comp_endPointConstantHom`).
- `gmEndPoint_comp_gmPowMap`: `gmEndPoint κ e ≫ gmPowMap κ N = Spec ĵ ≫ gmEndPoint κ e`. Both are
  points of `𝔾_m` over the same point of `Spec κ`, and both pull the coordinate back to
  `(t ^ ε) ^ N` (`gmOpen_hom_ext`, `endPowerMap_endLineCoordinate`).
