# A root basis of the compact Lie algebra modulo its Cartan

For a sorted weight basis $B$ of $L$ relative to an abelian subalgebra $H$,
`quotientRootBasis` projects the members of nonzero weight to $L/H$.
They span because the remaining members lie in $H$. A linear combination
projecting to zero belongs to $H$, so its coordinates at the retained
indices vanish by `SortedWeightBasis.repr_eq_zero_of_mem`. These coordinates
are the original coefficients. The resulting basis vectors retain their
weights for `quotientAd` by the bracket formula for the projection.

For a compact Cartan and a regular chamber element,
`exists_compactQuotientRootBasis` applies this construction to the sorted
basis of the complexified compact Lie algebra from `CompactCartanKRootBasis`.
The quotient basis has distinct weights, given by `compactWeightEquiv` of
precisely the compact roots, with both signs included. In fact each retained
basis vector gives a nonzero root vector in the compact algebra, so its root
is compact. Conversely, take a nonzero vector in the root space of a compact
root. This is a weight vector in the compact Lie algebra, and any nonzero
coordinate in the sorted basis identifies its weight. The resulting index
survives projection. Reindexing by a finite ordinal gives an ordered basis
for the exterior power calculation of relative cochain dimensions.
