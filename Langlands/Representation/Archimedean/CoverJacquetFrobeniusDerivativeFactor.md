# Hilbert factorization through compact Frobenius derivatives

The compact Frobenius function of a compact-finite vector \(v\) is
\(c(v)(k)=J(k^{-1}v)\), where \(J\) is the minimal Jacquet eigenquotient map.
`frobeniusCompactTest` views this function as a continuous compact function.
Its extension to a smooth normalized induced section supplies smoothness along
the compact one-parameter subgroups.

Given a finite family of words \(w_i\) in the real compact Lie algebra,
`frobeniusCompactDerivativeTests` sends \(v\) to the tuple of Haar \(L^2\)
classes of \(D_{w_i}c(v)\). The Hilbert norm of this tuple is the square root
of the sum of its squared coordinate norms. Compact right word derivatives
commute with compact left translations, so the tuple transforms by the
coordinatewise left regular action.

If the original Hilbert norm of \(v\) is bounded by a constant times the norm
of this tuple, `exists_frobeniusCompactDerivativeFactor` supplies a bounded
operator from the original Hilbert space to the tuple space. Pairing its
value at \(x\) with the tuple of \(v\) gives the original inner product of
\(v\) with \(x\). This is the equivariant adjoint factorization in
`HilbertAdjointFactorization`, applied using the unitary compact action on
the original Hilbert space and the left regular actions on the coordinates.
