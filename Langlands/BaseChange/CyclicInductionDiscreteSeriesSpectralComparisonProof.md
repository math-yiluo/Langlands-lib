# The Galois-averaged trace identity at a globalizing place

`Langlands.BaseChange.cyclicInductionDiscreteSeriesSpectralComparison` proves
`CyclicInductionDiscreteSeriesSpectralComparisonStatement` for independent
universes `u`, `v`, `uV` and `uW`. It gives the spectral comparison of
Henniart–Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean
Fields)* (1995), §§8.2–8.11, in a form that retains the possibility of a
vanishing trace sum.

The proof applies `cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma`
to `cyclicInductionFundamentalLemma.{0, 0}`. The spherical matching is needed
at finite completions of number fields, so both field universes here can be zero.
With regular transfer at the distinguished place and tests at two auxiliary
inert places, the ordinary and weighted simple trace formulas give an identity
on the prescribed Hecke fibre. Its coefficients away from the distinguished
place stay fixed as the matching pair varies.

`cyclicInductionDiscreteSeriesSpectralComparisonReduction` turns this identity
into the local formula. On the extension side, `inducedEulerCuspidalFiber`
identifies the fibre with a Galois orbit. Summing over the powers of the
generator counts each orbit member with multiplicity equal to the order of
the stabilizer. On the base side, uniqueness of arithmetic weak induction
leaves at most one isomorphism class. If the fibre is empty, the Galois sum
vanishes because the common extension-side coefficient is nonzero. Otherwise
the sum is a fixed scalar times the twisted trace of the unique term. The
reduction transports its irreducible, unitarizable, generic local component
and its intertwiner to universe `uV`, preserving that trace.
