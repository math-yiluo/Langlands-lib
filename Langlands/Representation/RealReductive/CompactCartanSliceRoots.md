# The root factors on a compact Cartan slice

The adjoint action of a compact Cartan subgroup is diagonal in the ordered basis of `CompactCartanSliceData`. Each root line has eigenvalue given by its determinant root character. Translating the base point by the exponential of a Cartan vector multiplies the eigenvalue by the exponential of the corresponding root form.

At a regular Cartan point the adjoint fixed space contains the Cartan and has dimension at most the Lie algebra rank. The dimension bound comes from `cartanRegularExponential` and the characteristic polynomial of the adjoint difference. A fixed complex root vector would have its real and imaginary parts in the Cartan, contradicting the nonzero root label. Thus every root factor is nonzero at that point.

`negativeLetterEquiv` identifies negative basis letters with positive roots by negating their labels. The correspondence uses the regular chamber and the one-dimensionality of root spaces. `prod_negativeFactors_eq` uses this equivalence and the uniqueness of the adjoint scalar on each root line to identify the geometric product with the opposite-root product in the compact Cartan character formula.
