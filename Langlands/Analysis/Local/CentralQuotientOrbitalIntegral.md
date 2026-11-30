# Orbital integrals computed on the full central quotient

The module `Langlands.Analysis.Local.CentralQuotientOrbitalIntegral` proves
`integral_centerQuotient_eq_mass_mul_orbitalIntegral`. Let `G` be a Hausdorff, locally compact,
second countable topological group, `g ∈ G`, `Z` the centre of `G` and `H` the centralizer of `g`
(`twistedCentralizer (MonoidHom.id G) g`), so `Z ≤ H`. The group `G`, the subgroups `Z`, `H`,
`Z ∩ H` (as a subgroup of `H`) and the quotients `Z \ G`, `H \ G`, `(Z ∩ H) \ H`, `G ⧸ Z` carry
their Borel σ-algebras. Suppose given

- a measure `μ` on `G`, finite on compact sets;
- measures `η` on `Z`, `ξ` on `H` and `ζ` on `Z ∩ H`, each right-invariant and finite on compact
  sets, with `η` moreover positive on nonempty open sets, and `ζ` carried to `η` by the
  identification of `Z ∩ H` with `Z`;
- quotient measures `ν_Z` on `Z \ G`, `ν_H` on `H \ G` and `ν_{ZH}` on `(Z ∩ H) \ H`, compatible
  with `μ / η`, `μ / ξ` and `ξ / ζ` respectively, `ν_{ZH}` of finite total mass, and the image of
  `ν_Z` on `G ⧸ Z` inversion invariant;
- a measurable `f : G → ℂ` and `b : G ⧸ Z → ℂ` with `b([t]) = f(t⁻¹ g t)`.

Then the integral of `b` for the image of `ν_Z` on `G ⧸ Z` equals
`ν_{ZH}((Z ∩ H) \ H) · orbitalIntegral g ν_H f`.

## Proof

The function `t ↦ f(t⁻¹ g t)` is invariant under left multiplication by `H`, hence by `Z`. By
`integral_descend_eq_integral_map_quotientInversion` (module
`Langlands.Analysis.Local.CentralQuotientOrbitalMeasure`) the integral of `b` is the integral of
its descent to `Z \ G` for `ν_Z`. The centre and the centralizer are closed. Integration in
stages, `IsCompatible.integral_descend_stages_of_haar` (module
`Langlands.Analysis.Local.QuotientHaarInStages`), writes this as the total mass of `ν_{ZH}` times
the integral of the descent to `H \ G` for `ν_H`. That descent is the conjugacy orbit function
of `f`, whose `ν_H`-integral is `orbitalIntegral g ν_H f` (module
`Langlands.TraceFormula.TwistedOrbital`).
