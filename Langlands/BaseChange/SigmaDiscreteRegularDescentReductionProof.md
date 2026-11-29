# Proof of the reduction of the regular σ-descent to two global statements and a local criterion

This module proves
`Langlands.BaseChange.SigmaDiscreteRegularDescentReductionStatement` at all
of its universe parameters `{u, v, uV, uW}`, as the theorem
`Langlands.BaseChange.sigmaDiscreteRegularDescentReduction`.

## Proof

Given the three hypotheses, the two global statements
`SigmaDiscreteTwistedGlobalizationStatement.{0, 0, uW, 0}` and
`CyclicStableCuspidalDescentTraceIdentityStatement.{0, 0, 0, 0}` and the
local criterion `RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW}`,
the theorem
`sigmaDiscreteRegularDescentStatement_of_globalization` of the module
`Langlands.BaseChange.SigmaDiscreteRegularDescentReduction` gives
`SigmaDiscreteRegularDescentStatement.{u, v, uV, uW}`. The proof is that
application; the argument is described in the Markdown page of
`Langlands.BaseChange.SigmaDiscreteRegularDescentReduction`:

- rank zero by the module
  `Langlands.BaseChange.SigmaDiscreteRegularDescentRankZero`;
- in positive rank, globalization of \((F, E, \sigma)\) by
  `Langlands.TraceFormula.cyclicFieldGlobalization`, then the three
  hypotheses at the completion \(K_{v_0}\) and the algebra
  \(K_{v_0} \otimes_K L\);
- the return from \((K_{v_0}, K_{v_0} \otimes_K L)\) to \((F, E)\) by the
  module `Langlands.BaseChange.SigmaDiscreteRegularDescentLocalModel`, which
  uses `Langlands.BaseChange.RegularSigmaLiftTransport` and
  `Langlands.BaseChange.SigmaDiscreteSeriesRingTransport`.

The theorem depends on the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
