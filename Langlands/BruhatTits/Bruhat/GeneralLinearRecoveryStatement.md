# Recovering upper triangular Bruhat factorization for `GL_N`

`GeneralLinearUpperBruhatRecoveryStatement` asserts that
`RationalBruhatStatement` implies `FieldUpperBruhatFactorizationTheorem`.
It specializes the rational Bruhat decomposition of Borel and Tits,
*Groupes réductifs* (1965), §5.15, printed p. 100, to the diagonal
torus and upper triangular parabolic of the general linear group.
The general statement and its source comparison are in
`Langlands.GroupScheme.Rational.Statement`.

The concrete conclusion applies over any field and in every rank,
including rank zero. For each invertible matrix it gives a product
of an upper triangular invertible matrix, a permutation matrix, and
an upper triangular invertible matrix.
