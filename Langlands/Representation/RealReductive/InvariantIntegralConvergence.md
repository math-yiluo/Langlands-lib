# Absolute convergence of the orbital integrals of Schwartz functions at regular points

Module `Langlands.Representation.RealReductive.InvariantIntegralConvergence`.

## Main result

`RealReductiveGroup.integrable_centralizingOrbitFunction_of_isRegular`: let `R` have
connected real points, `𝔥` be a Cartan subalgebra with Cartan subgroup `H`, `μ` a Haar
measure on `⁰G`, `μH` a right-invariant Haar measure on `H` and `ν` a measure on `H\⁰G`
compatible with them (`IsCompatible`). Assume the hypothesis `RegularOrbitalWeightIntegrableStatement R`:
the orbital integrals of the weights `Ξ (1 + σ)^{-r}` converge on `Z₀(γ)\⁰G` at regular `γ`.
Then for every `f` in the Harish-Chandra Schwartz space `R.schwartzSpace d f` and every
regular `γ ∈ H`, the function `H x ↦ f(x⁻¹ γ x)` (`centralizingOrbitFunction`) is integrable
for `ν`.

`RealReductiveGroup.integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet` applies this
to a θ-stable Cartan subalgebra with a positive system `P`. Its conclusion is the
convergence clause (a) of `InvariantIntegralRegularityStatement`, for every point `x` of
`rhoCoverRegularSet`. The point's first coordinate is regular by
`isRegular_of_mem_rhoCoverRegularSet`, since root spaces of θ-stable Cartan subalgebras are
one-dimensional (`finrank_cartanRootSpace_eq_one`).

This is the first assertion of Wallach 1988, Theorem 7.4.6 (printed p. 247) and of
Harish-Chandra's convergence theorem for Schwartz functions. The proof here derives it from
the convergence of the orbital integrals of the weight, so all the analysis is in that
hypothesis.

## Auxiliary results

- `isMulRightInvariant_of_finiteIndex_of_comm`: in a locally compact, second countable
  Hausdorff group with a closed abelian subgroup `H` of finite index, every Haar measure is
  right invariant. The subgroup is open (`Subgroup.isOpen_of_isClosed_of_finiteIndex`). A
  compact neighbourhood `K ⊆ H` of `1` has finite positive measure, and `K h = h K` for `h ∈ H`.
  So Mathlib's modular character (`modularCharacter`, with
  `map (· * g) μ = modularCharacter g • μ` from `isMulLeftInvariant_eq_smul`) is `1` on `H`.
  Some positive power of each element lies in `H` (`Subgroup.exists_pow_mem_of_index_ne_zero`),
  and positive reals have no torsion, so the modular character is trivial.
- `RealReductiveGroup.continuous_of_isSmoothOnZeroGroup`: a function on `⁰G` that is smooth in
  the exponential charts (`IsSmoothOnZeroGroup`) is continuous. This is read in the charted
  space of `R.zeroReductive hI` (`contMDiffAt_iff_contDiffAt_mul_exp`).
- `RealReductiveGroup.norm_le_of_schwartzSpace`: a Schwartz function satisfies
  `‖f g‖ ≤ ν_r(f) Ξ(g) (1 + σ(g))^{-r}`. Here `ν_r` is the seminorm
  `schwartzDerivativeSeminorm d [] [] r` (`HarishChandraSchwartz.norm_le_of_nu`).
- `RealReductiveGroup.nonempty_orbitalMeasureData`: at a regular `γ` the centralizer
  `Z₀(γ)` is unimodular, so `OrbitalMeasureData μ γ` is nonempty. Inside `Z₀(γ)`, the Cartan
  subgroup of the centralizer `𝔥_γ = R.fixedSubalgebra γ` is closed and abelian
  (`commute_of_mem_cartanSubgroup`). It has finite index
  (`relIndex_cartanSubgroup_fixedSubalgebra_ne_zero`), so the first auxiliary result applies.
  The quotient measure comes from `compatibleMeasureExists`.

## Proof of the main result

Let `Z₀ = Z₀(γ)`. Since `H` is abelian and contains `γ`, `H ≤ Z₀`. Also
`𝔥 = R.fixedSubalgebra γ` (`eq_fixedSubalgebra_of_mem_cartanSubgroup`), so `H` has finite index
in `Z₀`.

1. The hypothesis gives `r ≥ 0` such that the orbit function of `Ξ (1 + σ)^{-r}` is integrable
   for every orbital measure datum. Fix one datum (`nonempty_orbitalMeasureData`). The Schwartz
   bound and `integrable_twistedOrbitFunction_of_norm_le` then show that
   `Z₀ x ↦ f(x⁻¹ γ x)` is integrable on `Z₀\⁰G`.
2. Transport `μH` to `H` viewed as a subgroup of `Z₀`. The result is a right-invariant Haar
   measure, so `compatibleMeasureExists` gives a compatible measure `ν'` on `H\Z₀`. This space
   is finite, so `ν'` has finite total mass.
3. `IsCompatible.integrable_in_stages_iff` reduces integrability on `H\⁰G` to finiteness of the
   integral over `Z₀\⁰G` of the fibre integrals over `H\Z₀`. On the fibre over `Z₀ x` the
   integrand is the constant `f(x⁻¹ γ x)`, because elements of `Z₀` commute with `γ`. So the
   fibre integral is `ν'(H\Z₀) ‖f(x⁻¹ γ x)‖`, which step 1 makes integrable.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §7.4.6, printed p. 247.
- Harish-Chandra, *Harmonic analysis on real reductive groups I*, J. Funct. Anal. 19 (1975),
  §17, printed p. 145. There, convergence of the orbital integrals of the weights is the input
  to the convergence of those of Schwartz functions.
