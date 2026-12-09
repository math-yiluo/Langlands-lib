# Theorem I.6.6 of Kazhdan–Patterson over ℂ

The theorem `kpComplexJacquetFunctionalEquation` proves
`KPComplexJacquetFunctionalEquationStatement`: Theorem I.6.6 of D. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.6, printed p. 105, together with the
convergence assertions of Proposition I.6.1, for the principal series of
\(\mathrm{GL}_r(\mathbb C)\). The Jacquet integral, continued meromorphically in the parameter
\(s\), transforms under the intertwining integral \(I_\sigma\) by the explicit factor of the
statement.

## Proof

The theorem applies `kpComplexJacquetFunctionalEquationReduction`, a proof of
`KPComplexJacquetFunctionalEquationReductionStatement`, to proofs of its three hypotheses:

- `kpComplexIntertwiningConvergence` proves `KPComplexIntertwiningConvergenceStatement`: the
  intertwining integrals converge on their regions, take values in the principal series and are
  holomorphic in flat families (Proposition I.6.1).
- `kpComplexJacquetEntireContinuation` proves `KPComplexJacquetEntireContinuationStatement`: the
  Jacquet integral of a flat family continues to an entire function of \(s\).
- `kpComplexSimpleJacquetFunctionalEquation` proves
  `KPComplexSimpleJacquetFunctionalEquationStatement`: the functional equation for a simple
  reflection and entire continuations, on a nonempty open subset of the region of the reflection.

The page of `KPComplexJacquetFunctionalEquationReduction` describes the derivation: the
functional equation for simple reflections on their whole regions by the identity theorem, then
for all permutations by induction on the number of inversions, and finally for arbitrary
meromorphic continuations, which agree with entire ones on open dense sets.
