# Proof of finite character detection

`kpOrdinaryComponentDetection` applies
`L2Factorization.exists_finite_factor` with `finitePlaceFactorOccurrence` to
the closed irreducible subspace $P$. The completion chart identifies each
finite group of local points with a totally disconnected matrix group.
Pull back the resulting admissible irreducible representation along the
inverse chart. The occurrence map into the ambient Hilbert space is the
composite of the given map into $P$ with the inclusion. It remains nonzero
by injectivity, and the inclusion intertwines the restricted action with
the ambient one.

Choose these representations at every place in the finite set. Apply
`kpOrdinaryComponentWeight` to obtain the normalized tuple and the weight
formula simultaneously for all the commuting operators in the statement.
If a single character value vanished, the finite product in that formula
would vanish, forcing the weight to be zero.
