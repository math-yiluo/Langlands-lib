# Support of the covering class series

`kpTraceAntiGenuine` specifies that left translation by each coefficient acts on the test by the inverse of its faithful character. `kpTraceAntiGenuine.cutoff` proves that averaging against a central cutoff preserves this law, by commuting the coefficient past each central element and taking its character outside the integral.

`kpTrace_good_of_term_ne_zero` proves that a nonzero weighted term at a regular semisimple rational matrix forces its lift to be good. For the centralizer of the lift in the split quotient the proper projection has commuting image. Thus Haar measure on that centralizer is also right invariant. The orbital measure in the term is regular, nonzero and invariant under right translation by compatibility. The vanishing result of `KPTraceBadOrbits` now rules out a non-good lift.

`kpTrace_cover_support` assumes that every good regular elliptic rational lift lies over a rational central multiple of a regular elliptic power with scalar in the specified subgroup. For a finite list of regular elliptic matrices it deduces that the class series is supported on the image of `kpTraceClassOfParameter`, by applying `exists_kpTraceClassOfParameter` to each nonzero term.
