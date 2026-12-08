# Lattices stable under the integral matrix product order

A full \(\mathbb Z_p\)-lattice in the matrix product that is stable under its standard integral order has the form \(SP\), where \(S\) is the standard order and \(P\) is an invertible element of the matrix product. The definition `productRightGenerator` chooses \(P\).

Multiplication by coordinate idempotents decomposes the lattice into its projections. Each projection is a full lattice over the local coefficient valuation ring, since the center of the factor's integral matrix order acts on it. It is finite over that valuation ring by finite generation over \(\mathbb Z_p\). Applying the matrix-order lattice theorem in each coordinate yields \(P\).

An element \(b\) preserves the lattice by right multiplication exactly when \(PbP^{-1}\in S\). Necessity follows by testing \(P\in SP\). Sufficiency follows by writing \(XbP^{-1}=(XP^{-1})(PbP^{-1})\) for \(X\in SP\).
