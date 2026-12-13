# Exhaustion by selected summands

These Hilbert space lemmas address the passage from one orthogonal
decomposition to all irreducible subspaces in the lifted trace identity.

`le_closed_sum_of_nonorthogonal` takes a pairwise orthogonal family `B`,
a subspace `Y` contained in its closed sum and a predicate `P` true on
each member nonorthogonal to `Y`. It proves containment of `Y` in the
closed sum `S` of members satisfying `P`. Subtract from `y ∈ Y` its
projection onto `S`. The residual is orthogonal to the selected members
by projection. It is also orthogonal to each omitted member because both
`Y` and `S` are. It lies in the closed sum of `B` and is orthogonal to
that sum, so it vanishes.

`IsKPDiscreteAutomorphicRepresentation.transfer` starts with a genuine
irreducible subspace `Y` and another irreducible subspace `X` of the same
right regular representation with `Y` nonorthogonal to `X`. The identity
operator in `exists_linearIsometryEquiv_of_inner_ne_zero` yields a unitary
intertwiner from `Y` onto `X`. This preserves the coefficient character.
For a restriction along a homomorphism from a group in `Type`, compose
local intertwining maps into `Y` with the unitary map to `X`. Extending
the latter to a continuous linear map on the ambient space by projection
onto `Y` passes the closed span condition to `X`. Injectivity on `Y`
preserves the existence of a nonzero map. Thus the same local representation
witnesses isotypy in `X`.
