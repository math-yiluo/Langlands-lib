# Principal sections in the lower matrix chart

For the section construction, use two equal positive blocks over a
nonarchimedean local field \(F\) and a central cocycle cover by \(\mu_n(F)\),
with \(n\) nonzero in \(F\) and an open local splitting. Fix a uniformizing
element \(\varpi\) for the field valuation.

The lower block radical belongs to a principal level if and only if the
entries in its lower-left block lie in the corresponding power of the
maximal ideal. The same entrywise test applies to the inverse, since its
lower-left block is the negative of the original one. Multiplying the
matrix parameter by a nonnegative power of the uniformizer preserves the
ball. A scalar uniformizer power times the identity lies there precisely
when its exponent is at least the level depth.

For an arbitrary smooth covariance datum and a coefficient vector, take a
split principal level small enough that the intersection with the covered
parabolic fixes that vector. Use the compact double-coset section at the
identity. Every point in its nonzero support is parabolic times a lower
radical lift by the lifted Iwahori factorization. On a lower radical lift,
this factorization has its lower coordinate equal to the original matrix
coordinate. This follows by subtracting the two matrix coordinates and
using that a lower radical matrix in the upper parabolic is the identity.
The section therefore has exactly the characteristic function of the
principal matrix ball, times the vector, as its lower chart coefficient
(`lowerBlockBallValue`). The depth of the ball is `d * n` for some positive
`d`. Every value of the section is either zero or a parabolic translate of
the vector. These are the three conclusions of `exists_kpPrincipalMatrixSection`.
