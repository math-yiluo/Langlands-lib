# The two diagonal corner coordinates of an idempotent parabolic

For an idempotent \(e\) in an algebra \(B\) over a field \(F\), an element commuting with \(e\) is the sum of its components in \(eBe\) and \((1-e)B(1-e)\). `diagonalCornerEquiv` gives the algebra isomorphism from the product of the two corners to this centralizer. Its inverse projects onto the two components by multiplication on both sides by the corresponding idempotent. Orthogonality of \(e\) and \(1-e\) makes the cross products vanish.

`diagonalCornerHomeomorph` and `diagonalCornerUnitsHomeomorph` give the additive and multiplicative topological comparisons for the module topologies. These coordinates implement the two diagonal blocks used by Godement and Jacquet, *Zeta Functions of Simple Algebras* (1972), printed pp. 36–39, in their analysis of the upper triangular parabolic.
