# Expansion with a fixed choice of outside pairs

`kpTamePairExpansion` proves `KPTamePairExpansionStatement`. First apply `exists_tameOutside` and `kpRankTwoTamePowerAction` to each genuine discrete subspace with the required fixed vectors. Choose the resulting pair at each place, extending the assignment arbitrarily by the constant pair of ones on other subspaces.

For any assignment satisfying the same conditions, adapt the support argument of `KPTraceCoverData.exists_tameDiscreteExpansion`. A test with nonzero weight witnesses membership in the decomposition, genuineness and simultaneous outside invariance of a nonzero vector by `kpDiscreteTraceWeight_support` and `kpDiscreteTraceWeight_fixed`. Its first scalar estimate in `tameWordTrace`, divided by the positive square root of the local residue cardinality, gives a bound independent of the test and the subspace.

The chosen scalars now apply throughout this support. `hasSum_tameWords` restricts the sum for each test to the common support and converts the standard test letters to trace and determinant words. The empty word gives summability of the unweighted coefficients.

`KPTraceCoverData.eventually_tameFixed` verifies the fixed-vector condition for an individual genuine discrete reference subspace at almost every finite place, also in arbitrary positive rank and twist. Use `kpDiscreteSphericalComponent` on a tame trace model. `traceLocalEquiv_level` identifies the transported level with the normalized integral image. An intertwiner into the subspace is injective by irreducibility when nonzero, so it carries the model's nonzero fixed vector to a nonzero fixed vector in the subspace.
