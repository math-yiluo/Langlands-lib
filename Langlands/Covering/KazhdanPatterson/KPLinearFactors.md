# Simultaneous linear factors with common Haar normalization

For each split-centre-trivial cuspidal realization of $\mathrm{GL}_{r+1}$,
`kpLinearFactors` chooses restricted trace data on its canonical Hilbert
closure. The choice is independent of the test. It uses
`groupSchemeL2ExactRestrictedTraceFactorization` through
`nonempty_summandFactorization` with the integral open subgroups, their
volume-one local Haar measures and the pullback of archimedean Haar measure
in matrix coordinates. The comparison `SummandFactorization.c_eq` makes the
positive Haar scale common to all indices. For an empty index type any
positive constant works.

`kpLinearInfiniteRepresentation` is irreducible unitary. Its integrated
operator `kpLinearInfiniteOperator` on a smooth compact kernel is trace
class by the archimedean unitary trace theorem in these coordinates.
For an integrable restricted test with trace-class compression,
`kpLinearFactors_trace` computes the compressed trace as the common scale
times the infinite trace times the product of finite character distributions
over the displayed set $V$, provided all factors outside $V$ have integral
fixed lines. Otherwise the trace is zero. This uses the spherical dimension
bound and `trace_restrictedAdelicTest_corner` with no auxiliary Hecke places.

For an irreducible local component of a spectral presentation,
`kpLinearFactors_presented` uses the canonical completion for the band
inner product and local isotypy to identify that component with the chosen
factor. Transport of a nonzero fixed vector and the dimension bound give
`kpLinearFactors_fixedLines_of_system` whenever the exceptional set of an
attached spectral system lies in $V$.
