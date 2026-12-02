# The tangent space of the scalar-at-distinguished subgroup

`harrisScalarLieAtDistinguished` consists of the complex Harris Lie vectors
whose matrix at the distinguished place is scalar. Subtracting the
included distinguished trace-zero projection from any Lie vector leaves a
vector in this subspace. Harris Lie conjugation preserves the subspace,
so its real-form elements span it over `ℂ`.

The exponential curves of those real-form elements have scalar matrix at
the distinguished place and hence lie in `harrisScalarAtDistinguished`.
For a Harris pair module, a subspace invariant under that subgroup is
stable under these infinitesimal directions. Indeed, any linear functional
vanishing on the subspace vanishes on the orbit curve of each of its
vectors. The tangent condition makes its value on the derivative zero as
well. Separation by the algebraic dual and complex spanning give
`harrisScalarLie_stable`.

These are the infinitesimal factors of the real unitary product of
Kottwitz (1992), p. 655, with the compatibility between compact action and
its derivative of Knapp–Vogan (1995), (1.86)(ii).
