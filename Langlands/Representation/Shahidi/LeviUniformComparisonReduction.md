# Rectangular measures in the uniform comparison

`LeviRectangularLocalCoefficientGammaStatement` is the rectangular-measure
clause of `LeviUniformLocalCoefficientGammaStatement`, with the scalar measures
chosen before the representations. It inherits the conductor-zero and
self-dual Haar hypotheses and uses the Levi-stabilized Jacquet integrals.

`leviUniformLocalCoefficientGamma_iff_rectangular` proves that this clause
implies the equal-rank clause. At equal ranks at least two the proof applies
`exists_equalRankGeometricNormalized` to the two scalar measures already
chosen for that rank. Its exact equations identify the three radical measures
of the datum with the corresponding rectangular measures. These equalities
transport the comparison directly for all eligible representations. The
reverse implication projects the rectangular clause.

The local-coefficient conventions appear in Shahidi (1984), §0, p. 72,
equations (0.1)–(0.3). The geometric normalization follows pp. 75–77,
and the comparison is Theorem 5.1, p. 103, with the independence of the
measure normalization discussed on p. 68. F. Shahidi, *Fourier transforms
of intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math.
106 (1984), 67–111.
