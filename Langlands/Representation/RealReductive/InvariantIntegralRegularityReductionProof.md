# The regularity of the invariant integral from its inputs

Module `Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof`.

## Main result

`invariantIntegralRegularityReduction : InvariantIntegralRegularityReductionStatement`: the
regularity of Harish-Chandra's invariant integral (`InvariantIntegralRegularityStatement`,
Wallach 1988, 7.4.8–7.4.10, printed pp. 247–250; Bouaziz 1994, 3.3.1) follows from

- the integrability of the regular orbital weight for every real reductive group
  (`RegularOrbitalWeightIntegrableStatement`),
- the regularity of the invariant integral on compact Cartan subgroups
  (`CompactCartanInvariantIntegralStatement`) and its parametric form for smooth families of
  Schwartz functions (`ParametricCompactCartanInvariantIntegralStatement`),
- the continuity of the constant term of the `K`-conjugation average
  (`ConstantTermContinuityStatement`), and
- the reduction of the invariant integral to a Levi factor
  (`InvariantIntegralLeviReductionStatement`).

## Proof

Each clause of the target, for a group `R` with connected real points, a θ-stable Cartan
subalgebra `𝔥`, a positive system `P` and compatible measures, is a theorem of an imported
module:

- (a) absolute convergence at the regular points:
  `RealReductiveGroup.integrable_centralizingOrbitFunction_of_mem_rhoCoverRegularSet`, from the
  integrability of the regular orbital weight of `R`;
- (a) the smooth extension to `H̃''`: the function given by
  `RealReductiveGroup.exists_noncompactRegular_smooth_invariantIntegral` is smooth on the set
  where no noncompact imaginary root character is `1`, which contains `H̃''`
  (`rhoCoverImaginaryRegularSet_subset_noncompactRegularSet`);
- (a) the Schwartz bounds: `RealReductiveGroup.invariantIntegral_schwartzBound`;
- (b) compact support: `RealReductiveGroup.hasCompactSupport_invariantIntegral`;
- (c) smoothness across the walls of the compact imaginary roots:
  `RealReductiveGroup.exists_noncompactRegular_smooth_invariantIntegral`;
- (c) the two clauses on the normalizer of `H` and the imaginary signature:
  `RealReductiveGroup.invariantIntegral_normalizer_clauses`.

The smooth extension and Schwartz bound both use the same regular orbital weight premise
specialized to `R`. It supplies the absolute convergence required when applying the Levi
reduction to a Schwartz function on the regular set.

The premise `CompactCartanInvariantIntegralStatement` is not used: the parametric form covers
what the proof needs.
