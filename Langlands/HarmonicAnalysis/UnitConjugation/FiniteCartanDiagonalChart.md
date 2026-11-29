# A finite scalar-extension chart diagonalizing a regular Cartan

For a regular base point in a finite-dimensional semisimple algebra over a characteristic-zero field, `finiteCartanDiagonalChart` chooses one finite Galois extension and one algebra chart into a split product. The chart diagonalizes every regular point commuting with the base point, with distinct diagonal entries in each factor.

Over the algebraic closure the regular matrix product calculation diagonalizes the base point. Finite chart descent keeps its diagonal coordinates, so they remain distinct over the smaller field. Commutation with the base point forces each off-diagonal entry of a Cartan point to vanish. The scalar-extended regular points have the same centralizer as the base point. A pair of equal diagonal entries would make an off-diagonal matrix unit commute with that point and hence with the base point, contradicting distinctness there.

The fixed chart allows norm comparison constants to depend on the Cartan and on the algebra, with the discriminant governing the variation in the parameter. This is a split-coordinate route to the representative bound used in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2.

`FiniteCartanDiagonalChartProperty` gives the underlying proposition before the additional typeclass hypotheses of `FiniteCartanDiagonalChartStatement` are imposed.
