# Total mass of compatible quotient measures in stages

Let `G` be a Hausdorff, locally compact, second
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

The theorem `IsCompatible.measure_univ_stages_of_haar` gives
`ν_Z(univ) = ν_{ZH}(univ) · ν_H(univ)` in the extended nonnegative reals. The formula
also applies to infinite quotient masses.

## Proof

`exists_continuous_isNormalizingFunction` (module
`Langlands.Analysis.Local.QuotientNormalizingFunction`), which uses that `μ_Z` is right-invariant,
finite on compact sets and positive on nonempty open sets, gives a continuous normalizing function
`ρ` for `Z` with `∫_Z ρ(z g) dμ_Z(z) = 1` for every `g`. The nonnegative Weil formula for `ν_{ZH}`,
applied to `h ↦ ρ(h g)`, gives `∫_H ρ(h g) dμ_H(h) = ν_{ZH}(univ)`. Its inner integral equals one
by the identification of `μ_{ZH}` with `μ_Z`. Applying the nonnegative Weil formula to `ρ` on `G`
first with `Z` and then with `H` computes the integral as `ν_Z(univ)` and
`ν_{ZH}(univ) · ν_H(univ)`, respectively.
