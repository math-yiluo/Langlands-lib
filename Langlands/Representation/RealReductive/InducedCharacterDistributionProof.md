# The induced character formula in distribution form

`inducedCharacterDistribution` proves `InducedCharacterDistributionStatement`.
For connected real points, basic data `(δ, ν)`, and an inducing regular character
`Θδ`, the function `f Θ_ind` is integrable on the zero group for every test in
the statement. Its integral is the trace of the trace-class integrated normalized
induction. The proof uses the compact-picture trace calculation of Knapp,
*Representation Theory of Semisimple Groups* (1986), §X.3, in the Library's
zero-group coordinates.

The span of the continuous orbit of any nonzero vector is dense in the inducing
Hilbert space by topological irreducibility. The zero Levi is second countable,
so this span is separable. The disjoint open balls about the vectors of an
orthonormal Hilbert basis give a countable index set.

Restrict the ambient test to the zero group. The trace-class Levi kernel
theorem gives the common forward Haar scalar and relates the trace of the
integrated action to that of the full compact-picture kernel. The
operator-valued diagonal trace theorem identifies the latter trace with the
integral of the diagonal entry traces. Each entry trace is the integral of
the corresponding Levi test against `Θδ`.

The Levi-coordinate diagonal comparison identifies this iterated integral
with the product Haar integral in `integrable_inducedCharacter_mul`. That
result supplies absolute convergence and identifies the scaled product
integral with the integral of `f Θ_ind`. The pointwise integral formula for the
bounded integrated operator identifies it with the compact-support action used
in the trace calculation.
