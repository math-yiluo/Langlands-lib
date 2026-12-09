# Testing the rational Levi local coefficient

`HasNormalizedLeviCoefficientTests` means that at each real parameter
beyond some bound there is a section of the actual Shahidi source family
with Levi-stabilized Jacquet value one that satisfies the local-coefficient
equation for the proposed rational scalar. The section may depend on the
parameter.

`IsLeviLocalCoefficient.eq_of_tests` compares a given rational coefficient
and a proposed one on a right real ray using sections with nonzero source
values. Uniqueness of the weak intertwining integral and of the two stable
Jacquet values gives equality at each spectral point on the common ray.
For \(q>1\) these points form an infinite set, so the two rational functions
agree.

`isLeviLocalCoefficientGammaComparison_of_tests` uses the nonzero inducing
forms of one test family and the prescribed gamma factor and central
character scalar. The finitely many denominator roots exclude only
finitely many real parameters. The resulting identity gives the comparison
with the supplied intertwining and Jacquet measures. The test equation is
the Levi-stabilized form of Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984),
p. 72, (0.3).
