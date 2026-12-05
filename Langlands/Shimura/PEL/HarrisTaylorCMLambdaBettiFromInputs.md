# The λ-adic and Betti cohomology of a Harris level from three topological inputs

`Langlands.Shimura.PEL.HarrisTaylorCMLambdaBettiFromInputs` proves the comparison
`CMHarrisLambdaBettiComparisonStatement` (module
`Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs`). For each of the
following data:
- a complex uniformization `X_U(ℂ) ≅ I × Sh_U(ℂ)` of the Harris CM tower;
- a finite place `p` of `ℚ`;
- a place `λ` of `K` above `p`;
- a degree `i`;

it gives a `K_λ`-linear equivalence
`H^i(S_U ×_F F̄, W)_λ ≃ K_λ ⊗_K (I → H^i(Sh_U(ℂ), 𝒲))`.

The comparison is proved from three statements of the Library, taken as
hypotheses:
- `ArtinCohomologyComparisonStatement`: Artin's comparison of étale and singular
  cohomology with finite coefficients (SGA 4, Exposé XVI, Théorème 4.1);
- `ContractibleConstantSheafAcyclicityStatement`: constant module sheaves on
  contractible, strongly locally contractible, paracompact Hausdorff spaces have
  no higher cohomology;
- `CompactRealAlgebraicTriangulationStatement`: compact real algebraic sets
  admit finite triangulations (Łojasiewicz).

The second statement is the Library theorem
`Langlands.Cohomology.contractibleConstantSheafAcyclicity`, and the third
follows from `Langlands.Topology.SemialgebraicTriangulation.compactRealAlgebraicTriangulationReduction`
applied to `cylindricalAdjacency`, `barycentricSubdivision`, `quasiMonicShear`
and `sectionLiftTriangulation`. This file does not prove
`ArtinCohomologyComparisonStatement`; it remains a hypothesis.

## Main declarations

- `cmHarrisLambdaBettiComparison_of_inputs artin vanishing htri`: the three
  statements imply `CMHarrisLambdaBettiComparisonStatement` for every level `U`,
  coefficient representation `ρ` and choice of the remaining tower data.
- `cmHarrisLambdaBettiComparison_of_artin_triangulation artin htri`: the same
  conclusion with `vanishing` supplied by `contractibleConstantSheafAcyclicity`.
- `cmHarrisLambdaBettiComparison_of_artin artin`: the same conclusion with the
  triangulation statement supplied by `compactRealAlgebraicTriangulationReduction`
  and its four inputs, so that Artin's comparison is the only hypothesis.

## Proof

The Harris domain is locally connected (`locallyConnectedSpace_harrisDomain`).
The space `X_U(ℂ)` of complex points of the level after base change along the
embedding of the uniformization is Hausdorff (`cmHarrisComplexLevel_t2Space`).
Given `htri`, it has a finite triangulation `T`
(`cmHarrisComplexLevel_finiteTriangulation`), and the open stars of the vertices
of `T` cover it (`FiniteTriangulation.iUnion_vertexOpenStar`). On this cover:
- the sections of the integral coefficient sheaf over the tuple intersections
  are finitely generated (`cmHarrisIntegralSections_moduleFinite`);
- the torsion and replicated Betti sheaves are acyclic for the Čech terms, by
  `cmHarrisTopologicalCoefficient_termAcyclic` and
  `cmHarrisReplicatedBetti_termAcyclic`, which use `vanishing`;
- the torsion Čech complexes are the reductions of the integral one
  (`cmHarrisIntegralCochainReductionIso`);
- after extension of scalars to `K_λ`, the integral and rational Čech complexes
  agree (`cmHarrisVertexStarScalarCochainIso`).

`cmHarrisFiniteBettiCochainsOfOpenCover` assembles these into the finite
cochain data `CMHarrisFiniteBettiCochains`. From these data and `artin`,
`cmHarrisLambdaBettiOfFiniteCochains` constructs the equivalence of the
statement.

## Source

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655: the local system attached to a
  representation, tensored with `K_λ`, comes from a smooth `λ`-adic sheaf, which gives the
  comparison of `λ`-adic and Betti cohomology. M. Harris and R. Taylor, *The geometry and
  cohomology of some simple Shimura varieties*, 2001, §III.2, printed pp. 94–96, construct
  the `λ`-adic coefficient sheaves of the tower from a stable lattice.
- J. S. Milne, *Étale Cohomology*, 1980, Chapter V, §1, printed pp. 163–164: the cohomology
  of an `ℓ`-adic sheaf is the inverse limit of the torsion cohomology groups.
- SGA 4, Tome 3, Exposé XVI, Théorème 4.1(ii), printed pp. 232–233, and Exposé XI,
  Théorème 4.4(iii), printed pp. 74–75: Artin's comparison of étale and ordinary cohomology
  with finite coefficients, the hypothesis `artin`.
- S. Łojasiewicz, *Triangulation of semi-analytic sets*, Ann. Scuola Norm. Sup. Pisa 18
  (1964), Theorems 3 and 4, printed p. 464: compact real algebraic sets are triangulable.

The route through Čech complexes of a vertex-star cover is derived and not taken from these
sources.
