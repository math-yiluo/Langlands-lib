# Extending a word comparison across zero coefficients

`KPSphericalCuspidalFamily.SupportedWordComparison` describes three families of weights, on covering terms, linear cuspidal classes and signed corrections. At every place outside the finite test set and every standard generator, its scalar must be uniformly bounded on the union of the three supports. For every word in these scalars and their complex conjugates, there are three unconditional sums. The covering sum plus the correction equals the cuspidal sum.

The spectral conditions apply only on the supports. For a covering term, membership in a specified lift fibre is equivalent to equality of its assigned system with that fibre's prescribed system. Each designated linear class has its prescribed system, and all linear classes on the support have the corresponding singleton isobaric parameters. Each supported correction has a parameter obtained from a block product with block count different from one.

## Extension argument

`SupportedWordComparison.extend` assumes `CompatibleFibres`. It leaves the parameter of every nonzero term untouched. For a zero term belonging to a designated fibre or representing a designated singleton it chooses that prescribed parameter. Compatibility and `datum_eq_iff` make this unambiguous. All remaining zero terms get the constant system with every eigenvalue one. This construction also works for an empty designated family.

The three sums remain unchanged term by term. The new scalar bound is the maximum of the original bound, the bound from `KPUnitarySatakeParameter.bound_star` on the standard Hecke element for the designated systems, and the norm of the scalar for the constant system. The predicate in `WordTraceComparison` is the union of the covering support with the designated fibres. For a zero term in this union, compatibility shows that equality of parameters recovers its entire fibre membership condition.

## Application to KP lifts

`kpOutsideLiftFibre_compatible` obtains compatibility for the actual lift fibres using `kpOutsideLiftSpectrum_eq_iff` on their intersections and `kpOutsideLiftFibre_mem_iff` to transport membership across equal parameters. The outside spectra in these lemmas agree definitionally with `KPSphericalCuspidalFamily.parameters`. This application uses the given Hilbert symbol formula for the Steinberg defects and continuity of the completion identifications in both directions.
