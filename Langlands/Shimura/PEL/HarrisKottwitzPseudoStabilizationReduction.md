# Reduction of Harris pseudo-stabilization to covariant tests

Kottwitz applies the trace formula to two real tests with the same stable orbital integrals
in the proof of Lemma 4.2 of *On the λ-adic representations associated to some simple
Shimura varieties* (1992, p. 661). The trace formula comparison uses tests covariant
under the full centre.

`HarrisKottwitzCentrallyCovariantComparison` states the weighted trace comparison for
such covariant tests with equal stable orbital integrals at density scale one. It retains
the division, signature and spectral hypotheses of the pseudo-stabilization statement.
`HarrisKottwitzPseudoStabilizationStatement.of_centrallyCovariant` deduces that statement
from the comparison.
The stable value formulas for the original tests give equality of their stable orbital
integrals. On a nonelliptic class both integrals vanish, and on an elliptic class they equal
the same compact-form expression. The coefficient character is continuous, so one can
apply compact central averaging. The resulting tests satisfy the full central covariance
and the required stable equality. Their trace predicates agree with those of the original
tests on the real representations with the inverse character. This transfers both the
vanishing hypotheses and the specified traces on the finite family.
