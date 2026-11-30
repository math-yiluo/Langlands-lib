# Weil integration in stages with a finite intermediate quotient measure

The module `Langlands.Analysis.Local.QuotientHaarInStages` proves
`IsCompatible.integral_descend_stages_of_haar`. Let `G` be a Hausdorff, locally compact, second
countable topological group and `Z ≤ H ≤ G` closed subgroups. The groups `G`, `Z`, `H`,
`Z ∩ H` (as a subgroup of `H`) and the quotients `Z \ G`, `H \ G`, `(Z ∩ H) \ H` carry their Borel
σ-algebras. Suppose given

- a measure `μ_G` on `G`, finite on compact sets;
- measures `μ_Z` on `Z`, `μ_H` on `H` and `μ_{ZH}` on `Z ∩ H`, each right-invariant and finite on
  compact sets, with `μ_Z` moreover positive on nonempty open sets, and `μ_{ZH}` carried to `μ_Z`
  by the identification of `Z ∩ H` with `Z`;
- quotient measures `ν_Z`, `ν_H`, `ν_{ZH}` on `Z \ G`, `H \ G` and `(Z ∩ H) \ H` compatible with
  `μ_G / μ_Z`, `μ_G / μ_H` and `μ_H / μ_{ZH}` (`IsCompatible`, module
  `Langlands.Analysis.Local.QuotientMeasure`).

If `ν_{ZH}` has finite total mass `c`, then for every measurable `F : G → ℂ` invariant under left
multiplication by `H`,

`∫ descend Z F dν_Z = c · ∫ descend H F dν_H`.

## Proof

`exists_continuous_isNormalizingFunction` (module
`Langlands.Analysis.Local.QuotientNormalizingFunction`), which uses that `μ_Z` is right-invariant,
finite on compact sets and positive on nonempty open sets, gives a continuous normalizing function
`ρ` for `Z`: `∫_Z ρ(z g) dμ_Z(z) = 1` for every `g`. Applying the Weil formula for `ν_{ZH}` to
`h ↦ ρ(h g)` on `H` gives `∫_H ρ(h g) dμ_H(h) = c`; the total mass is nonzero by compatibility.
Hence `ρ / c` is a normalizing function for `H`. By `IsCompatible.integral_descend_eq`, both
quotient integrals are integrals over `G` of `F` against these two weights, which differ by the
factor `c`.

The argument extends `IsCompatible.integral_descend_stages` (module
`Langlands.Analysis.Local.QuotientInStages`), where the smaller subgroup is discrete and carries
counting measure, to a closed smaller subgroup with a Haar measure.
