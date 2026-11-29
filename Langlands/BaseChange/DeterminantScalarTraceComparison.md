# Trace comparison for determinant characters acting by scalars

`finrank_eq_one_of_scalarAction`: an irreducible representation in which
every group element acts by a scalar has a one-dimensional carrier. The
span of any nonzero vector is an invariant line and exhausts the
representation.

`distribution_of_scalarAction`: let \(G\) be a Hausdorff, totally
disconnected, locally compact group with a Haar measure, and let an
irreducible admissible representation of \(G\) act by the scalars
\(\chi(g)\). For a Schwartz–Bruhat test \(f\) the integrated action is the
integral of \(f\chi\) acting by scalar multiplication, and the trace
distribution of \(f\) is that integral.

`DeterminantScalarTraceComparisonStatement`, proved by
`determinantScalarTraceComparison`, has the following setting. \(F\) is a
nonarchimedean local field and \(E\) is a commutative \(F\)-algebra with its
module topology which is cyclic for an automorphism \(\sigma\) of degree
\(l\) (`IsCyclicAlgebra`); this covers a cyclic field extension and a cyclic
product algebra. \(\pi\) and \(\tau\) are irreducible admissible
representations of \(\mathrm{GL}_n(F)\) and \(\mathrm{GL}_n(E)\). For a
character \(\omega\) of \(F^\times\), the representation \(\pi\) acts by
the scalars \(\omega\circ\det\) and \(\tau\) by
\(\omega\circ N_{E/F}\circ\det\), and both of these characters of the
general linear groups have open kernels. The conclusion is a
\(\sigma\)-intertwiner \(A\) of \(\tau\) such that, for all Haar measures on
the two groups and every concordant pair \((\varphi,f)\) of Schwartz–Bruhat
tests, the twisted trace of \(\varphi\) against \(A\) equals the trace
distribution of \(\pi\) on \(f\).

The norm is invariant under \(\sigma\), so the upper character is
\(\sigma\)-invariant and the identity map is an intertwiner. The two
characters agree at associated pairs by the determinant formula for the
cyclic norm. The open kernels make the characters locally constant, so
multiplying the tests by them (`characterMultiplyTest`) keeps both
functions in the Schwartz–Bruhat spaces; without an open kernel the product
of a test nonzero at the identity with the character need not be locally
constant. The weighted functions are therefore integrable for the supplied
Haar measures, and the norm-compatible weights preserve concordance
(`AreConcordant.mul_characters`). The Weyl integral comparison
`concordantIntegrableIntegralEquality` for integrable concordant functions
then gives equality of the two integrals, which are the two traces by
`distribution_of_scalarAction`.

This is an internal calculation in the Library's models of the twisted and
ordinary trace distributions.
