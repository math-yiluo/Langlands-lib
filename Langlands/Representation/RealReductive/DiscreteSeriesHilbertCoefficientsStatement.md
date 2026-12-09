# The discrete-series test using Hilbert-space coefficients

Suppose the norm-one subgroup of a linear real reductive group \(G\) is all of
\(G\). For an irreducible Hilbert representation, `IsDiscreteSeries` is
equivalent to unitarity and square-integrability of all Hilbert-space
coefficients for Haar measure on \(G\). The measure used by `IsDiscreteSeries`
is the pullback along the norm-one subgroup inclusion.

The equivalence follows from the density of \(K\)-finite vectors,
unimodularity, and `memLp_two_coefficients_of_one`. The latter promotes one
square-integrable coefficient of two nonzero vectors to square-integrability
of every coefficient.
