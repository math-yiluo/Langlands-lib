# The trace identity on the Hecke fibre of a globalized discrete series

`cyclicInductionDiscreteSeriesFibreTraceIdentity` proves
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` by applying
`cyclicInductionDiscreteSeriesFibreTraceFromFundamentalLemma` to
`cyclicInductionFundamentalLemma`. The spherical matching in this argument
takes place over finite completions of number fields, so both field universes
in the fundamental lemma can be zero. The two prescribed local fields and
the representation space retain their independent universes.

The reduction follows the simple trace comparison of Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*,
§§8.2–8.10. Regular transfer and two inert auxiliary places give tests for
the ordinary upper and weighted lower simple trace formulas. A rational
orbit meeting the local support conditions gives a nonzero selecting trace.
The fundamental lemma allows spherical insertions away from the finite
level, so the comparison isolates the desired Hecke data.

The reduction fixes the away factors while varying the distinguished
matching pair. It adjusts the lower coefficients for the prescribed sign
eigenvector. With the measures, representations and coefficients fixed,
the ordinary and twisted trace families then have a common sum for each
regular matching pair in the statement.
