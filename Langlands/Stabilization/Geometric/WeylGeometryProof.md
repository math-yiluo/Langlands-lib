# Regularity and Jordan invariance of generalized Weyl polynomials

`weylGeometry` proves `WeylGeometryStatement`. The objective is to compare
the generalized Weyl polynomials entering Arthur's admissibility condition
in *A stable trace formula I. General expansions*, §1, pp. 15–16, and to
control their coefficients topologically.

## Commuting perturbations

Suppose \(A,N\) are commuting linear endomorphisms and \(N\) is nilpotent.
For a scalar \(t\) outside the finite root set of the characteristic
polynomial of \(A\), the operator \(M=tI-A\) is invertible. Its inverse
commutes with \(N\), so \(B=M^{-1}N\) is nilpotent. Its characteristic
polynomial is a power of \(X\). Evaluation at \(1\) gives
\(\det(I-B)=1\), whence
\[
 \det(tI-A-N)=\det(M)\det(I-B)=\det(tI-A).
\]
The field has characteristic zero and is infinite. Equality on this
infinite complement gives equality of polynomials. In particular, if
\(U\) is unipotent and commutes with \(A\), apply this argument to
\(A-I\) and \(A(U-I)\) to get the same characteristic polynomial for
\(AU-I\) and \(A-I\).

## Application to the adjoint representation

Use `Lie.finiteCoordinates` on the Lie algebra. In these coordinates
the rational matrix of `Lie.adjointRepresentation` acts by the adjoint
action. Indeed, `rationalMatrix_eq_affineMatrix` evaluates the matrix
on the affine point over the field itself. The two maps used to form
this point from a rational point coincide by uniqueness of the map to
the terminal object. Now `adjointRepresentation_affineAction` identifies
the actions, and conjugation by the coordinate isomorphism preserves
the characteristic polynomial, also after subtracting the identity.

For \(x=su\) as in `HasSemisimplePart`, take the matrices of \(s,u\)
for \(A,U\). The hypothesis on \(u\) applies to this algebraic
representation and the matrices commute. The perturbation result
gives \(P_x=P_s\).

Each matrix entry varies continuously in the rational point topology.
Subtract the identity and use `continuous_matrix_charpoly_coeff` at
each degree. On the height domain, work separately on each component,
restrict to the height subgroup, project to a place and transport the
coefficients by the continuous isomorphism with the completion.
Continuity into the product follows coordinate by coordinate. Finally,
a central translate belongs to the orbit with trivial conjugating
element, so `weylTuple_of_mem_orbit` gives the required equality.
