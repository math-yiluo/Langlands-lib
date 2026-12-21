# Separating points in types B and C

For the split symplectic and odd special orthogonal models over a
p-adic field, let \(P_j\) stabilize the first \(j+1\) coordinate vectors'
span, with \(0\le j<n\). The point `separatingPoint K b i` belongs to
\(P_j\) exactly when \(i\ne j\). The existential version `single_separate`
provides the separation condition used for standard flag models.

Write \(R(x)\) for the pinned simple root matrix at \(i\) in `SplitBC`
and \(J\) for the antidiagonal Gram matrix. We take \(R(1)^t\). Its
inverse is \(R(-1)^t\) by the root addition law. The product \(J^2\)
is \(-1\) in type C and \(1\) in type B, as follows by multiplying
the entries at reversed indices. Thus
\[
  R(x)J R(x)^t J = R(x)J^2 R(-x) = J^2
\]
by `rootMatrix_transpose_gram`. Cancelling \(J\) gives the isometry
condition. Transpose preserves determinant, so the odd orthogonal
point also satisfies the special determinant condition.

The block strictly below cut \(i+1\) contains the entry \(1\) at
\((i+1,i)\). For every other cut, the corresponding lower block is
zero in both the matrix and its inverse. The first off-diagonal term
crosses only the designated cut, as does the reflected term if it
crosses any cut in this range. The short type B quadratic term occurs
only at the last index and can cross only the last cut. Applying the
coordinate criterion for flag preservation to both matrices proves
the equivalence. The condition is vacuous at rank zero.
