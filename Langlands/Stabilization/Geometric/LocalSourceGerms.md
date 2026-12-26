# The local weighted difference on source orbital tests

James Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 30–31, reduces the expansion (3.3) to the diagonal (3.4) before
representing the difference locally by an orbital integral. This module gives
that deduction for the `SourceSpace` model over a nonarchimedean local field of
characteristic zero. The tests are the source quotient `M.tests.Q` with the
normalization and twist of `M.D` and convergence proof `M.d`. The two weighted
integrals are `C.E.integral C.stable` and `C.invariant.integral` with the very
same `ComparisonInputs C` used in the paired expansion. Their difference in
this order is `weightedDefect C`.

## The filter and the ordinary germ

`sourceRegularNear L D` restricts the regular points approaching the stable
class `D.c` to the common regular locus `L.L.regular`. If an orbital test
vanishes there near the class, choose a clopen neighbourhood of `D.c` where
this holds. Projection by its characteristic function preserves the
orbital values on the preimage and kills the others. Thus the projected test
vanishes on the whole common regular locus. `leviSeparation` makes its class
zero. This proves `detects_sourceRegular` and hence equality of the null
submodules for the two filters. The local dual and finite dimensionality are
therefore unchanged. `isGerm_sourceRegularNear` applies `ordinaryShalikaLaws`
with the finiteness in `D` and restricts the resulting testwise equality.

## From the pair of expansions to a representative

`weightedGermData_of_source` uses `PairedGermExpansion` and the convergence of
common regular evaluations to `D.near (equisingularSupport L)`. The latter is
the convergence conclusion of `RegularEquisingularStatement` at `D`. The two
expansions already have the same diagonal `D.ordinary`. For each strict
intermediate term the lower comparison `PriorSourceGerms Q t` identifies the
two germs at an earlier triplet and puts their common value in the indicated
singular space. Its membership in `sourceGeom` lets `sourceStabilityLaws` apply
the larger Levi part of `LocalInductionHypotheses (ComparisonAssertion P) t L`
to compare the upper integrals.

`SourceTopTerms` isolates the two ways of treating the ambient term on p. 31.

* The descent alternative takes the parallel finite expansions, with common
  linear maps back to ambient distributions and arguments approaching the
  lower centres in the equisingular domains. Each selected lower germ belongs
  to a strictly earlier triplet. Pulling back the lower equalities and taking
  their finite intersection identifies the two sums.
* The central alternative requires equality of the elliptic coordinates in
  a basis over the ambient class and vanishing of the test on the remaining
  vectors. The range inclusions for those coordinates are the support parts
  of the two expansions. `top_cancel_of_central` compares the evaluations of
  the sums term by term.

The resulting `weightedDefect_source_germ` is (3.4) with the sum over the
Levi basis written as evaluation at the ordinary projection.
`exists_source_local_epsilon` restricts the weighted difference to the local
dual. Evaluation of compact orbital tests onto the dual of that space is
surjective by `exists_localRepresentative`. Compose a linear right inverse
with the restriction to obtain one linear choice of tests. Its values on
`D.distributions` are prescribed for every input test. The ordinary germ and
(3.4) give the prescribed nearby regular values whenever the ambient term
alternative holds for that input.

These are conditional local calculations. The paired expansions, convergence,
induction inputs, and the applicable descent formulas or elliptic coordinate
identities and parabolic vanishings are hypotheses. The descent data record
the properties used in the calculation without constructing a centralizer.
This module does not identify these source tests with a prescribed central
character quotient, or glue the local choices over different centres.
