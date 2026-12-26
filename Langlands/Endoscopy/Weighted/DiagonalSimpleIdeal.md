# Simple vanishing over the field of definition

On a rational chart of a diagonal pencil, `SimpleAway` says that for every maximal ideal $Q$ avoiding the parameter $t$, the function is outside $Q^2$. On the smooth curve this condition expresses order at most one off the marked fibre.

`simpleAway_of_representative` derives this condition from the polynomial test `DiagonalChart.Simple` over extension fields in the universe of the coefficient fields. Map the rational chart to an algebraic closure of the residue field of $Q$. Embed the splitting field $K$ there over $k$. The universal property of $K\otimes_k(-)$ and the splitting isomorphism extend the residue map to a point of the split chart. Its kernel contracts to $Q$, so the parameter is nonzero at the lifted point. Membership in $Q^2$ would imply membership in the square of the lifted kernel, contradicting `DiagonalChart.notMem_sq_of_simple`.

`SimpleSections.simpleAway` applies the argument to a polynomial evaluated on a tuple of sections in the first chart. The chosen polynomial representatives of the components give a representative of the evaluation by functoriality of substitution. In particular this applies to the reduced discriminant of a transverse tuple.
