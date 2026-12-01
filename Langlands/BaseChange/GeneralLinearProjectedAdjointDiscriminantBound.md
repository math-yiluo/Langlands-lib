# A discriminant lower bound for projected adjoint minors

Over a normed field, fix a compact set of frames in `GL_n` and a bound
`R ≥ 1` on the ratios of the norms of the diagonal eigenvalues.
`GeneralLinearProjectedAdjointDiscriminantBoundStatement` gives a common
nonnegative constant `C`. For each frame in the set and each such
diagonal element, some square coordinate minor of the conjugated
adjoint defect projected to the strictly lower entries satisfies
`sqrt ‖D‖ ≤ C * ‖minor.det‖`, where `D` is the Weyl discriminant.

The proof uses `generalLinearAdjointLowerMinor` to choose one ordering
of the eigenlines whose projected adjoint minor is nonzero. On the
compact family of frames, the maximum of the norms of these finitely
many determinants has a positive lower bound. The defect acts on each
of the selected columns by its corresponding eigenvalue ratio minus
one. Swapping the indices of a ratio changes the norm of the defect
factor by a ratio of eigenvalue norms, which is at most `R`. Pairing
the opposite factors in `weylDiscriminant_diagonalUnits` bounds the
square root of the discriminant norm by the product on the selected
columns times a constant depending on `R` and the dimension.

Cauchy–Binet expresses the determinant on the selected eigenframe
columns as a sum of products of coordinate minors and minors of the
column matrix. The latter minors are bounded on the compact family.
The norm of the sum is therefore bounded by a constant times the
largest coordinate minor. This gives the claimed inequality.

The discriminant formula comes from the group discriminant in Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), printed p. 105 (PDF p. 116). The minor estimate is
derived by the projected adjoint calculation and Cauchy–Binet.
