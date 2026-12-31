# Matching on all symmetric tests

The theorem `sliceMatches` proves `SliceMatchesStatement` by applying
`JointMatchesStatement` with the given slice family. `SliceOperatorsStatement`
supplies one continuous table for each parameter space. The finite values
are the local traces of its fixed finite tests. `SliceProductsStatement`
gives `PacketProducts` using these same values and tables.

For `WeightedProducts`, choose the lift and the normalized presentation
supplied by `SliceIdentity`. Take the entire local value array to be the
traces of the corresponding integrated operators. The infinite entries
multiply to the prescribed table entry by `OnSlice`. At a displayed finite
place the definition of `sliceFactors` gives exactly the test whose trace
was used in the finite array. The weighted identity for this array is then
the input equality, with the same proper term.

Density puts every parameter in the closure of the span of its generators,
so the family's spanning property gives the required span of test images.
The spectral frame gives common norms and, by `Selected.RankBound.ofFrame`,
the rank estimate at the family's Hecke bound. The two test maps agree as
functions and the integral estimate holds with constant one by the seminorm
identity. Every omitted place is finite and outside the initial set, giving
uniqueness and the trivial pairing there. These facts supply the remaining
hypotheses of the joint comparison.
