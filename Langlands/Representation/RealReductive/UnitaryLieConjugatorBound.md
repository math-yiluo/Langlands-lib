# A quantitative bound on unitary Lie-algebra conjugators

`unitaryLieAngleConjugation` maps the real angles linearly to the
conjugate of their imaginary diagonal by a fixed unitary element.
`norm_unitaryMatrices_le_of_lieAngleConjugation` bounds the matrix of
that element when the angle norm is at most \(R\), the conjugate matrix
norm is at most \(S\), and all angle gaps in each factor have a common
lower bound \(0<\delta\leq 1\).

The spectral projection at a diagonal eigenvalue is a product of linear
matrix factors divided by the product of its differences from the other
eigenvalues. The numerator is bounded using the matrix and angle bounds.
The gap gives a lower bound on each factor in the denominator. The
projection's diagonal entries have absolute values equal to squares of
entries of the conjugator, by the signature adjoint formula for its
inverse. Summing the entry bounds along each row gives an operator norm
bound of \(\max(1,n)((1+R+S)/\delta)^n\) for the conjugator.
