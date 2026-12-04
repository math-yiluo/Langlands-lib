# Strict maximal Jacquet tests from the ordered segment formulas

`exists_terminalSplitShape_eq_kpMaximalJacquetShape` shows that every
maximal cut whose position is divisible by the base rank is the
terminal-first cut `KPSegment.terminalSplitShape` at an interior
segment boundary. `IsKPTerminalSplitJacquetTensor` states that the
normalized Jacquet module of a head along such a cut is a metaplectic
tensor of a terminal head in the first block and an initial head in the
second block, with chosen central characters.

`IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts` takes the
ordered Jacquet formulas as hypotheses:

- at cuts not divisible by the base rank the normalized Jacquet module is
  zero, so it passes the strict local spectrum test with the constant
  annihilator \(1\);
- at every divisible cut the Jacquet module satisfies
  `IsKPTerminalSplitJacquetTensor`.

It also assumes that the base representation is irreducible and that the
step of the segment is positive. The base then has a smooth central
character by smooth Schur theory and admits a real determinant unitarizing
twist. Any unitarizing twist of the head has exponent equal to the base
exponent minus the mean segment exponent. The normalized Jacquet twist
comparison transports the first-block spectrum calculation of
`strictLocalSpectrum_twist_terminalSplitTensor` to the genuine Jacquet
module after the ambient twist (`strictLocalSpectrum_of_eq_terminalSplitShape`).
The conclusion is `HasStrictUnitaryKPJacquetSpectra` for the head.

These are the Jacquet-module inputs to the square-integrability clause of
Kaplan, Lapid and Zou, Proposition 7.2 (printed p. 1082). The ordered
Jacquet formulas themselves are hypotheses here.
