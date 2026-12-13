# From spectral comparison to the lifted trace identity

`kpCuspidalSpectralReduction` proves `KPCuspidalSpectralReductionStatement`.
It assumes the full signed comparison `KPCuspidalSpectralComparisonStatement`.

Use the exceptional set supplied by that comparison. For each larger set
and the stated local data, take an orthogonal decomposition of the
discrete part by `exists_orthogonal_irreducible_family`. Right translation
preserves the norm by construction. Select the members genuine for the
given character that lift outside the finite set. The comparison supplies
the desired irreducible admissible isotypic components on the finite set.

For any other genuine irreducible subspace with the required lifts, each
nonorthogonal member of the decomposition is genuine and has the same
isotypic restrictions by `IsKPDiscreteAutomorphicRepresentation.transfer`.
Retain all the local lifting witnesses, transporting just the isotypy
condition. Thus each such member is selected, and
`le_closed_sum_of_nonorthogonal` gives the required exhaustion.

Finally `exists_positive_product_test` gives detecting tuples from the
local components. `KPHeckeSpectralComparison.hasSum` then removes the
outside and infinite-place variables. Negating the signed linear term
gives exactly the product of the prescribed local distribution characters.
