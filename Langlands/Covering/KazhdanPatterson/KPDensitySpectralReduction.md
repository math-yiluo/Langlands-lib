# Reduction to detection by tempered characters

`KPTemperedTraceVanishing μ f` requires the trace of the integrated operator
of `f` to vanish for every irreducible admissible complex representation
on a space in `Type` that is tempered modulo the center for every Haar
measure on the central quotient. The quotient carries the Borel structure.
This auxiliary condition removes the coefficient character restriction
from condition (4) of `KPKazhdanDensityStatement`, which follows Li,
*La formule des traces pour les revêtements de groupes réductifs connexes II*,
Théorème 5.8.10, pp. 854–856.

For an anti-genuine test the two trace conditions agree. Indeed,
`genuine_of_distribution_ne_zero` uses Schur's lemma to give a scalar
central character χ. Translating the test on the left by a central
coefficient element ι(a) multiplies the test by ε(a). By the translation
formula for characters this multiplies the trace by χ(ι(a)). Cancellation
of a nonzero trace proves equality of the two scalars for each a.

`kpKazhdanDensity_of_temperedOrbital` assumes that this unrestricted
vanishing for an anti-genuine test on each of the specified covers implies
vanishing on good regular orbits. Under that hypothesis it proves the
four-way equivalence. The geometric equivalence gives (1) iff (2), and
conjugation invariance of characters gives (1) implies (3). Restriction to
tempered representations gives (3) implies (4). The scalar argument and
the hypothesis give (4) implies (2). The spectral detection hypothesis
itself is outside this reduction.
