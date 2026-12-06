# Reindexing the inverse Harris character sum

The theorem `harrisRegularEllipticCharacterReindexing` compares the inverse
character sum over a supplied `StableClassMeasures` with the diagonal orders
from `harrisRegularEllipticClasses`. It uses the character function of the
actual real trace distribution and the central character of the irreducible
algebraic coefficient.

The inverse of a diagonal representative has the reciprocal eigenvalues in
the same positions. Invertibility makes each entry nonzero, and inversion
preserves distinctness. `regular_inv_of_diagonal` gives regular
semisimplicity of the inverses.
Taking inverses also preserves ordinary conjugacy. Thus
`harrisRegularCharacterConjugacy` identifies the inverse character values for
corresponding representatives.

When the diagonal orders represent distinct classes, exhaustiveness on each
side and pairwise distinctness give a bijection from the supplied indices to
the diagonal indices. The finite sum is transported through that bijection.
In rank two with a single real place, the exchange puts both diagonal orders
in the same class. The supplied family then has exactly one index, by its
exhaustiveness and distinctness. Its inverse character value equals the value
at the inverse of either diagonal order.
