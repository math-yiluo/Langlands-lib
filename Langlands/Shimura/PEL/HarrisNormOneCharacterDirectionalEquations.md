# Directional differential equations on regular Harris Cartan slices

Fix a regular diagonalization of a norm-one point, a tempered
representation with the specified central character, and its regular
character function. On the translated centralizer slice, multiply the
character by the product of the Vandermonde determinants of the matrix
eigenvalues at the real places.
`HarrisNormOneCharacterDirectionalEquationsStatement` asserts that for
each real slice direction there is a monic polynomial in the
corresponding constant directional derivative which kills the weighted
character germ at every regular parameter. The polynomial is fixed as
the parameter varies.

The complexified slice tangent is the kernel of the complexified
conjugation difference. In the chosen bases its image is diagonal,
since a matrix that commutes with a diagonal matrix with distinct
entries is diagonal. The lifted diagonal matrix units therefore span
the complexified slice. A real directional derivative is the same
linear combination of the complex coordinate derivatives. Apply
`matrixProductRadialAnnihilator` to this linear polynomial with the
eigenvalues from `harrisNormOneCharacterRadialEquations`. Evaluating the
resulting ideal relation at the weighted character germ gives the
directional equation.
