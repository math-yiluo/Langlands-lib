# The p-adic field tower of a coefficient cycle

The base field of the datum is realized over the p-adic field of its residue
characteristic. The reference component of the coefficient cycle inherits
these scalars through the specified embedding of the base. This gives
`UnramifiedEtaleCoordinates.Cycle.fieldPadic` and the scalar tower used in
spherical base change.

The supplied topologies are the finite-dimensional module topologies and
the supplied valuative relations extend the p-adic valuative relation.
Uniqueness identifies these data with the canonical p-adic data. In
particular, the ramification indices are computed from the original
normalized discrete valuations. Their equality follows by evaluating the
unramified valuation identity of the datum at the residue characteristic.
