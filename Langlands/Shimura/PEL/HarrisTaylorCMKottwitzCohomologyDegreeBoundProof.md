# Cohomological degree bound for the Harris CM tower

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisKottwitzCohomologyDegreeBound`
proves `CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR}` from
`HarrisTaylorCMKottwitzTraceIdentityInputs`. Under the statement's division and signature
hypotheses, the underlying module of the λ-adic cohomology representation at a small
level \(U\) is a subsingleton for each coefficient place \(\lambda\) and each degree
\(i > 2(n-1)\).

## Proof

The theorem applies `cmHarrisKottwitzCohomologyDegreeBound_of_inputs` from
`HarrisTaylorCMCohomologyDegreeBoundReduction` to two Library theorems.

- `cmLevelRelativeDimension` from `HarrisTaylorCMLevelDimensionProof` supplies smoothness
  of relative dimension \(n-1\) for the representing scheme over \(F\). The reduction
  passes to the geometric level over \(\overline{F}\) and bounds its Krull dimension
  by \(n-1\).
- `Langlands.Geometry.EtaleDerivedSections.torsionCohomologicalDimension.{0}` from
  `Langlands.Geometry.EtaleCohomologicalDimensionProof` supplies vanishing in degree
  \(i > 2(n-1)\) at each torsion stage of the coefficient system on that geometric level.

The reduction then takes the limit of the stage cohomology representations and extends
scalars to the coefficient field \(K_\lambda\). The limit has zero underlying module
because each stage has zero underlying module, and scalar extension preserves zero.

## Sources

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura
  Varieties* (2001), §III.1, pp. 91–92, for the geometry of the CM levels.
- *SGA 4*, Exposé X, Corollary 4.3, and J. S. Milne, *Étale Cohomology* (1980),
  Chapter VI, Theorem 1.1, p. 221, for the torsion cohomological dimension bound.
- R. Kottwitz, *On the λ-adic Representations Associated to Some Simple Shimura
  Varieties* (1992), §5 and (6.1), p. 664, for the degree range in the trace formula.
