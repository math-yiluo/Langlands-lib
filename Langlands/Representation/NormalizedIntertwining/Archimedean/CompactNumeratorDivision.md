# Scalar division of archimedean compact numerators

The compact-picture map transports an operator between induced spaces to the
spaces at inducing exponents zero. With admissible target blocks, each fixed
input to the transported numerator gives an entire scalar function against
every algebraic linear functional. The proof uses
`MeromorphicFamily.exists_chartNumerator_expansion` to write the output
chart as a finite linear combination with entire coefficients. A linear
left inverse to compact restriction lifts that expansion.

`MeromorphicFamily.exists_of_weaklyEntire` assembles an entire numerator from
vector values that are entire against every linear functional and agree with
induced intertwiners on a dense subset. The parameter maps are continuous.
Linearity and the intertwining equations extend by scalar continuity and
separation by the algebraic dual. In the exponent-zero picture the compact
action is constant and the Lie action is affine in the exponents. The affine
formula makes each side of the Lie intertwining equation continuous under
every linear functional. A linear left inverse to compact restriction
extends the resulting operator to the full chart space.

`MeromorphicFamily.exists_dividedNumerator` assumes admissible target
blocks, continuous exponent maps, and a scalar divisor with dense
nonvanishing locus. It also assumes entire scalar quotients at all chart
evaluations on the compact restrictions of \(K\)-finite induced vectors.
The proof replaces each coefficient in the finite expansion by its quotient,
then applies the assembly theorem with a prescribed entire denominator
that is nonzero somewhere.

The scalar division packages those quotients into a single global
presentation. It supplies the operator-valued assembly for a formalization
of Mœglin and Waldspurger's quotient holomorphy argument. In §I.8, p. 634,
the article composes with a holomorphic local right inverse at the
surjectivity point. [Article](https://www.numdam.org/articles/10.24033/asens.1595/)
