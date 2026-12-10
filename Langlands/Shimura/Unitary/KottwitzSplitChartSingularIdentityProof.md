# The singular orbital identity at the split charts

The theorem `splitChartSingularOrbitalIdentity` proves
`SplitChartSingularOrbitalIdentityStatement` (module `KottwitzSplitChartSingularParts`) in the
universes `{u, v, w, uU}`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Proof

The theorem applies `splitChartSingularOrbitalIdentity_of_factor` (module
`KottwitzSplitChartSelfDualAssembly`) to the four inputs that it assumes, all proved in the
Library:

- `UpperFactorSingularIdentityStatement.{u, v, w, uU}` (module
  `KottwitzSplitChartFactorSingularStatement`), the signed orbital identity at singular
  semisimple elements of a single upper factor, proved by `upperFactorSingularIdentity` (module
  `KottwitzSplitChartFactorSingularIdentity`);
- `SelfDualPiStatement` in the universes `{0, v, v, 0}` and `{0, v, max v uU, uU}`, proved by
  `Langlands.HarmonicAnalysis.UnitConjugation.selfDualPi` (module
  `Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi`). These are the volume comparisons of
  self-dual measures for the ordinary and the twisted centralizers;
- `SplitChartCentralizerLengthStatement.{u, v, w, uU}` (module
  `KottwitzSplitCentralizerLengthStatement`), the split-rank formulas for the two centralizers,
  proved by `splitChartCentralizerLength` (module `KottwitzSplitCentralizerLengthProof`).

The universe parameters are those that `splitChartSingularOrbitalIdentity_of_factor` requires for
each input, so the proof is a single application.

## Origin

This is the comparison of orbital and twisted orbital integrals at singular semisimple norms
of Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (Annals of Mathematics Studies 120, 1989), Chapter 1, Lemmas 3.6 and 3.7 (printed
pp. 26–27), for the split unramified charts. The reduction to the upper factors and the measure normalizations are explained in
`KottwitzSplitChartSelfDualAssembly.md`.
