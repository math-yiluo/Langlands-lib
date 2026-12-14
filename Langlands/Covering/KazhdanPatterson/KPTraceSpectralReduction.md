# Finite-place comparison from elliptic Hecke moments

`kpTraceMomentFamily` packages a family of the moment limits in
`KPTraceHeckeLimit` for supported test pairs. The Hecke characters have bounded
evaluations and admit simultaneous conjugation of the evaluations. The selected
linear index is unique in its fibre. A single nonzero complex factor and a fixed
natural multiplicity for each matching covering index work for all supported
tests. The approximating nets and majorants may depend on the tests.

`kpTraceMomentFamily.of_replacement` extends the resulting summable identity
to all pairs whenever each local test admits a supported replacement preserving
both the linear value and every corresponding covering value. It applies
`kpTraceHeckeLimit.copies` to the product of those replacements and rewrites
each factor. Indices with multiplicity zero contribute no copies.

`kpTraceMomentFamily.comparison` applies this argument to the local conditions
of `KPTraceComparisonStatement` and its finite products of character traces.
For the covering indices one assumes genuine discrete automorphic subspaces
and irreducible admissible isotypic components at the selected finite places.
The two descriptions of the covering topology agree because the same map from
the adelic local factor is a homeomorphism for both. Hence
`KPComparisonPair.exists_elliptic_replacement` applies at each place.
`kpFinitePlace_genuine_of_isotypic` gives the character of the coefficient
group required for preservation of every covering trace.

This implication only needs moments for tests supported over the regular
elliptic set at the second auxiliary place. It does not construct the moment
family or the discrete summands. Identification of their local components
outside the selected set with the prescribed lifts is a separate condition.
