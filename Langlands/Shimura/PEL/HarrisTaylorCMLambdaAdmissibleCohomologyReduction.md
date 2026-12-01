# Reduction of the admissibility of the CM λ-adic tower to statements on étale cohomology

This module proves that
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.CMHarrisLambdaTowerAdmissibleContinuousStatement`
(module [HarrisTaylorCMLambdaAdmissibleStatement](HarrisTaylorCMLambdaAdmissibleStatement.md))
follows from four statements: the normal-level invariants statement and three
statements on the étale cohomology of the geometric CM levels. It does not
prove that proposition outright: the four inputs are hypotheses of its
theorem.

## Objects

The binders are those of
[HarrisTaylorCMLambdaAdmissibleStatement](HarrisTaylorCMLambdaAdmissibleStatement.md):
the CM data `D`, the Harris signature charts `C`, the named construction
premises, `q`, `existence`, `geometry`, coarse rigidity `hRigid` at every
small level, the coefficient representation `ρ` over a number field `K`, a
finite place `p` of `ℚ`, a place `l` of `K` above `p` with completion `K_λ`,
and a degree `d`. Write `ℓ = harrisCoefficientPrime p`,
`R = HarrisCoefficientIntegers K p`, and `X̄_U` for the value at a small level
`U` of `cmGeometricSchemeTower`.

## Result

`cmHarrisLambdaTowerAdmissibleContinuous_of_cohomologyStatements`: assume

1. `hN : CMHarrisLambdaNormalInvariantsStatement` (module
   [HarrisTaylorCMLambdaNormalInvariantsStatement](HarrisTaylorCMLambdaNormalInvariantsStatement.md));
2. `hAFG`: if `A` is a division algebra, then for every small level `U`,
   `DivisibleSystem.EtaleAdicFiniteGenerationStatement X̄_U R ℓ`;
3. `hfin`: if `A` is a division algebra, then for every small level `U`,
   `HarrisCMCohomology.HarrisCMCohomologyFiniteStatement` at `U` for
   `m = ℓ`;
4. `hsm`: if `A` is a division algebra, then for every small level `U`,
   `HarrisCMCohomology.HarrisCMGaloisCohomologySmoothStatement` at `U` for
   `m = ℓ`.

Then `CMHarrisLambdaTowerAdmissibleContinuousStatement` holds.

Proof: apply `cmHarrisLambdaTowerAdmissibleContinuous_of_levels` (module
[HarrisTaylorCMLambdaAdmissibleReduction](HarrisTaylorCMLambdaAdmissibleReduction.md))
to `hN`. Its two level hypotheses ask, when `A` is a division algebra, for
finite-dimensionality over `K_λ` and continuity of the Galois orbits of the
value at every small level `U` of `cmHarrisLambdaLevelCohomology`. That value
is `cmHarrisLambdaCohomology` at `U` by definition
(`cmHarrisLambdaLevelCohomology_obj`). The two hypotheses are supplied by
`cmHarrisLambdaCohomologyFiniteDimensional_of_statements` and
`cmHarrisLambdaCohomologyContinuous_of_statements` (module
[HarrisTaylorCMLambdaLevelFiniteContinuous](HarrisTaylorCMLambdaLevelFiniteContinuous.md))
from `hAFG`, `hfin` and `hsm` at `U`.

## Mathematical origin

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), III.2, pp. 96–97, derive the admissibility and the
Galois continuity of `lim→_U H^i(X_U ×_F F^ac, L_ξ)` from the comparison of
levels for normal subgroups and from the finite-dimensionality and
continuity at each finite level. For the last two, the `λ`-adic cohomology
is built, as in J. S. Milne, *Étale Cohomology* (1980), Chapter V, §1, from
the cohomology of torsion coefficients; their finiteness and Galois
smoothness give finiteness and continuity at each level. The module combines
the two reductions for the Library's `λ`-adic tower.
