# Cyclic unit matching in higher rank

`KPTameCyclicHigherRank` concerns a cyclic extension of characteristic zero
nonarchimedean local fields with compatible valuations and module topology, a
continuous norm-kernel character, a basis and a nonzero sign eigenvector. For
$m>1$ and any two Haar measures, assume the integral subgroup indicators match
at nonelliptic points of $\mathrm{GL}_m(E)$ whose restriction is regular
semisimple. Then they match at all points with regular semisimple restriction.

`kpTameCyclicHigherRank` derives this criterion from
`cyclicInductionSpectralMatching`. First, `kpUnitTest` realizes the indicator as
a Schwartz–Bruhat function on each group. At nonzero determinant order, the
valuation of the determinant differs from one, and likewise for the restricted
matrix by `determinant_restrictionEmbedding` and `EllipticStar.norm_valuation_one`.
Conjugation preserves the determinant, so the integrands on both sides vanish.
This and the nonelliptic hypothesis give the required orbital matching away from
the elliptic locus of determinant order zero.

For each irreducible square-integrable representation, choose the generic lift
from `cyclicInductionDiscreteSeriesLift`. The trace identity on the two tests
is `kpTameCyclicUnitTrace`, which uses the assumption $m>1$. This supplies the
spectral hypothesis and finishes the proof.
