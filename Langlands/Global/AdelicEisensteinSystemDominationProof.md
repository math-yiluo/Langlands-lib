# Domination of the Eisenstein characterizing system by `Ξ_main`

`Langlands.Global.eisensteinSystemDomination` proves
`Langlands.Global.EisensteinSystemDominationStatement.{u}` at an arbitrary universe `u`.
The regularity threshold is chosen before the coordinates and the bounded open set.
On every sufficiently large growth stage at the chosen compact open level, the analytic
system implies `Ξ_main`, all its solutions are automorphic, and at a regular parameter
its solution set is a singleton represented by the Eisenstein series.
[Statement](AdelicEisensteinSystemDominationStatement.md)

## Proof

The proof supplies the six inputs of `eisensteinSystemDomination_of`. That reduction
constructs the admissible `Ξ_main` data on the full coordinate space and the
characterizing equations on the bounded open set. It uses the cuspidal vanishing
criterion to prove domination and the common growth bound to put the regular
Eisenstein series in the fixed stage. Automorphy, regular uniqueness, and injectivity
of the stage's map to functions give the singleton.
[Domination reduction](AdelicEisensteinSystemDominationReduction.md)

1. `eisensteinHarishChandraEquations_of_induced` passes the uniform convolution equations
   of `inducedHarishChandraEquations` from the twisted inducing form to its absolutely
   convergent Eisenstein sum.
   [Harish-Chandra equations](AdelicEisensteinHarishChandraEquations.md)
2. `eisensteinCuspidalTestSystem_of` takes `eisensteinStandardization`,
   `eisensteinUniformCuspidalExpansion`, regular uniqueness, the cuspidal projection
   decomposition, `leviCuspFormPairingMajorant`, and automorphy of parameter twists.
   The applications that provide regular uniqueness, the projection decomposition,
   and twist automorphy are detailed below.
   [Cuspidal test reduction](AdelicEisensteinCuspidalTestSystemReduction.md)
3. `eisensteinCommonGrowth` gives a level and a single exponent bound for the regular
   Eisenstein series, including all enveloping-algebra derivatives.
   [Common growth](AdelicEisensteinCommonGrowthProof.md)
4. `parabolicCuspidalVanishing` gives the vanishing criterion (8.1).
   [Cuspidal vanishing](AdelicParabolicCuspidalVanishingProof.md)
5. `localFinitenessSolutionAutomorphy_of` uses `uniformGrowthLocalFiniteness` and
   `localFinitenessCenterStability_of adelicEnvelopingCenterConjugation` to give
   automorphy of the dominated solutions at every parameter.
   [Automorphy reduction](AdelicLocalFinitenessSolutionAutomorphy.md)
6. `positiveTorusSplitComponent` realizes the relevant positive torus points of
   `Ξ_main` in the corresponding split components.
   [Split components](AdelicPositiveTorusSplitComponentProof.md)

For the projection decomposition, `parabolicLeviCenterRestriction` yields arithmetic
Harish-Chandra finiteness via `arithmeticHarishChandraFiniteness_of_leviCenterRestriction`.
The two results yield parabolic finiteness by
`parabolicHarishChandraFiniteness_of_arithmetic_and_center`, and hence exponent
decomposition by `automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness`.
The existence of automorphic cuspidal projections follows from
`cuspidalProjectionExistenceReduction` applied to the pairing majorant, cuspidal
vanishing, `parabolicReproducingKernel`, and `continuousCuspidalProjectionExistence`.
`cuspidalProjectionDecompositionReduction` then combines this existence with
`constantTermAutomorphy`, cuspidal vanishing, and exponent decomposition.
[Projection existence](AdelicCuspidalProjectionExistenceReduction.md),
[projection decomposition](AdelicCuspidalProjectionDecompositionReduction.md)

The proof applies `parameterTwistCenterFiniteReduction` to the same finite restriction
of centers. `parameterTwistAutomorphy_of_centerFinite` then gives automorphy of all
parameter twists, and `eisensteinRegularAutomorphyReduction` gives automorphy of the
regular Eisenstein sums.
[Center finiteness of twists](AdelicParameterTwistCenterFiniteReduction.md),
[regular automorphy](AdelicEisensteinRegularAutomorphyReduction.md)

For regular uniqueness, `cuspidalExponentAscent_of_boundedness` supplies the exponent
ascent from `cuspidalExponentBoundedness`, cuspidal vanishing, and constant-term
automorphy. `leadingCuspidalInjectivityReduction` combines ascent and vanishing to give
injectivity of the leading cuspidal components. The application of
`eisensteinRegularUniqueness_of` uses this injectivity, the projection decomposition,
the uniform expansion, and the automorphy of twists and of regular Eisenstein sums.
[Exponent ascent](AdelicCuspidalExponentNonexistenceReduction.md),
[leading cuspidal injectivity](AdelicLeadingCuspidalInjectivityReduction.md),
[regular uniqueness](AdelicEisensteinRegularUniquenessReduction.md)

## Provenance

The construction follows Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.4, Proposition 8.4 and its proof
(pp. 223–224), in the fixed-stage Fréchet setting of §8.6 (p. 226). The proof combines
the automorphy argument of Lemma 8.1 (§8.1, pp. 221–222) with the `Ξ_main` equations
and local finiteness of §7.2 (pp. 211–212). The proof of regular uniqueness uses the
cuspidal comparison of §6, in particular Theorem 6.3 and (6.21)–(6.22).
The registered source is `bernstein-lapid-2024-meromorphic-continuation-eisenstein`
with collection fingerprint
`58ab0c92242c29f17cc38fcfde3d73082e15f023a033c1c808282eb783f293b1`.
[Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
