# Bernstein–Lapid Theorem 2.3 on finite central coverings

`coverEisensteinTheorem` proves `CoverEisensteinTheoremStatement` over number
fields. It assembles the Fréchet meromorphic continuation of the covering
Eisenstein series, the meromorphic continuation of global intertwining
operators, the functional equations, and the two root-hyperplane assertions.
The agreement formulas use the defining Eisenstein sums and intertwining
integrals in sufficiently regular regions. [Bernstein–Lapid, Theorem 2.3 and §8.6](https://doi.org/10.1090/jams/1020)

- `coverEisensteinMeromorphicContinuation` applies the principle of meromorphic
  continuation to the covering analytic system. Weighted Siegel estimates
  give the required local finiteness. The cuspidal equations and regular
  uniqueness identify the continued solution with the convergent series and
  give local uniform-growth Fréchet presentations.
- `coverIntertwiningMeromorphicContinuation` reads the operator from a
  difference of Eisenstein constant terms. A finite span of regular
  intertwining values and point evaluations on a basis give the meromorphic
  coefficients of the automorphic target functions.
- `coverEisensteinFunctionalEquation` compares the continued series in a
  regular region by the tested Bruhat formulas and cuspidal injectivity.
  The comparison extends by scalar meromorphic uniqueness after transport
  through the parabolic presentations and compact subgroups.
- `coverIntertwiningRootHyperplane` factors the standard operator along
  elementary intertwining steps. The factors constrain its poles to the
  inverted roots, and the transports preserve the source root-hyperplane
  bounds. `coverEisensteinRootHyperplane` first clears a common root product
  in the standard cuspidal tests. Cuspidal separation of automorphic line
  jets and holomorphic division transfer this product to all scalar
  evaluations, and the finite compact cutoff formula transports the result.
