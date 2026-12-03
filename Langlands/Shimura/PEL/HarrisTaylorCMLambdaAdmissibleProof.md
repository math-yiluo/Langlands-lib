# Fixed-vector comparison, admissibility and Galois continuity of the CM λ-adic tower

This module proves
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.CMHarrisLambdaTowerAdmissibleContinuousStatement`
at its universe parameters `wS` and `wR`. The theorem is
`cmHarrisLambdaTowerAdmissibleContinuous`.
[HarrisTaylorCMLambdaAdmissibleStatement](HarrisTaylorCMLambdaAdmissibleStatement.md)

## Statement

The theorem takes the CM data `D`, the Harris signature charts `C`, the
construction and representability premises, and coarse rigidity `hRigid`
at every small level. The coefficients come from a representation `ρ` over
a number field `K`, a finite place `p` of `ℚ`, and a place `l` of `K` above
`p` with completion `K_λ`. The cohomological degree `d` is arbitrary.

When `A` is a division algebra, the colimit leg from each small level
to `H = cmHarrisLambdaTowerCohomology` is injective and its image is the
subspace fixed by that level. The representation of the finite adelic
points on `H` is smooth, and its fixed vectors under every open subgroup
are finite-dimensional. For each compact open subgroup `J`, the Galois
orbit maps on the `J`-fixed vectors of `H` are continuous for the
coefficient-field module topology.

## Proof

The module applies `cmHarrisLambdaTowerAdmissibleContinuous_of_cohomologyStatements`.
Write `ℓ = harrisCoefficientPrime p`,
`R = HarrisCoefficientIntegers K p` and `X̄_U` for the value at a small level
`U` of `cmGeometricSchemeTower`. The reduction takes four inputs.
[HarrisTaylorCMLambdaAdmissibleCohomologyReduction](HarrisTaylorCMLambdaAdmissibleCohomologyReduction.md)

1. `cmHarrisLambdaNormalInvariants` proves `CMHarrisLambdaNormalInvariantsStatement`
   by finite étale trace and averaging over the finite group of deck transformations.
   [HarrisTaylorCMLambdaNormalInvariants](HarrisTaylorCMLambdaNormalInvariants.md)
2. `DivisibleSystem.etaleAdicFiniteGenerationStatement` proves
   `DivisibleSystem.EtaleAdicFiniteGenerationStatement X̄_U R ℓ`, the finite-generation
   theorem for `ℓ`-adic cohomology on `X̄_U` with coefficient ring `R`.
   [EtaleAdicFiniteGeneration](../../Cohomology/DivisibleSystem/EtaleAdicFiniteGeneration.md)
3. `HarrisCMCohomology.harrisCMCohomologyFinite` applies proper étale
   finiteness to `X̄_U` with the finite locally constant coefficients `B_r`
   of each torsion stage at `m = ℓ`.
   [FiniteProof](../../Cohomology/HarrisCMCohomology/FiniteProof.md)
4. `HarrisCMCohomology.harrisCMGaloisSmoothFiniteLevelReduction` gives
   `HarrisCMGaloisCohomologySmoothStatement` at `m = ℓ` once classes of a separable
   algebraic base change are known to descend to finite subextensions. A class
   from a finite subextension is fixed by its Krull-open fixing subgroup. The
   proof supplies finite-level descent via `baseChangeCohomologyFiniteLevelReduction`,
   using `baseChangeSectionsFiniteLevel` for sections in the kernel of a sheaf map
   and `baseChangeInjectiveAcyclic` for acyclicity of pulled-back injectives.
   [GaloisSmoothFiniteLevel](../../Cohomology/HarrisCMCohomology/GaloisSmoothFiniteLevel.md),
   [ReductionProof](../../Cohomology/EtaleBaseChangeFiniteLevel/ReductionProof.md),
   [SectionsProof](../../Cohomology/EtaleBaseChangeFiniteLevel/SectionsProof.md),
   [InjectiveAcyclicProof](../../Cohomology/EtaleBaseChangeFiniteLevel/InjectiveAcyclicProof.md)

The reduction uses the normal-level invariants to identify level cohomology
with fixed vectors in the colimit. Finite generation of the adic limit gives
finite-dimensionality after extension of scalars to `K_λ`. Smoothness of
the torsion stages gives continuity of the adic Galois orbits and hence of
the `λ`-adic Galois orbits at each small level. Each open subgroup contains
a small level, so its fixed vectors form a subspace of a finite-dimensional
level space. A continuous linear left inverse to the inclusion into that
level space carries the orbit maps back to the compact open fixed space.
[HarrisTaylorCMLambdaAdmissibleReduction](HarrisTaylorCMLambdaAdmissibleReduction.md),
[HarrisTaylorCMLambdaLevelFiniteContinuous](HarrisTaylorCMLambdaLevelFiniteContinuous.md)

## Mathematical origin

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), III.2, pp. 94–97, derive admissibility and Galois continuity of
`lim→_U H^i(X_U ×_F F^ac, L_ξ)` from the comparison of levels for
normal subgroups and from finite-dimensionality and continuity at each finite
level. The `λ`-adic cohomology at a level is built from the cohomology of
torsion coefficients, as in J. S. Milne, *Étale Cohomology* (1980),
Chapter V, §1. Proper étale finiteness is SGA 4, Tome 3, Exposé XIV,
Corollaire 1.2. The finite-level descent argument for Galois smoothness
uses the cohomological continuity of SGA 4, Tome 2, Exposé VII,
Théorème 5.7 and Corollaire 5.8.
