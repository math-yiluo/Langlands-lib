# Weyl bounds for basic imaginary induction

`RealReductiveGroup.IsFiniteTemperedCharacterSum` means equality on the regular
locus of the norm-one subgroup with a finite sum of regular characters of
irreducible tempered representations. We use the same Haar measure and trivial
split character for each summand. Repetitions are allowed.

On a group of inner type with full norm-one subgroup, the sum satisfies
`HasPolynomialWeylBound`. Apply `temperedCharacterBasicInequality` to every
summand. For real exponents $d_j$ use $N=\sum_j\lceil d_j\rceil$ as a common
natural degree. The base $1+\sigma(g)$ is at least one by nonnegativity of
Cartan length. Multiply the triangle inequality by $|D(g)|^{1/2}$ and sum the
resulting bounds, taking the sum of their constants. This also covers the empty
sum.

`ParabolicPair.isFiniteTemperedCharacterSum_of_basic` applies this description
to basic normalized induction on connected real points with full norm-one
subgroup. It assumes that the exponent is imaginary on the trace-orthogonal
complement of the ambient split center in the inducing split part. The split
component is trivial, so the split character hypothesis of
`exists_temperedRegularCharacterSum` holds. That theorem gives a sum representing
the trace, and `normOneRegularCharacter` identifies it on the regular locus with
the given regular character of the induction.
