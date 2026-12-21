# Comparing singleton Weil classes

`initialWeilMatch` proves `InitialWeilMatchStatement`. The matrix equations give a linear equivalence by `Matrix.toLin'OfInv`. The intertwining identity becomes the commutation condition for an equivalence of representations by multiplicativity of `Matrix.toLin'`. Conversely the matrices of an equivalence and its inverse satisfy the three equations by the injectivity of that same linear map on matrices.

A singleton `matrixConstituents` gives continuity by excluding the empty branch of the definition. `weilConstituents_irreducible` identifies its unique entry with the basis class of the given representation. By `basisOf_eq_iff`, two such classes agree exactly when both representations are equivalent to the same chosen representative. Compose the equivalences in the appropriate direction and use injectivity of the labelling map.
