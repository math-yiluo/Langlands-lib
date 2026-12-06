# Tangent determinant at a Hermitian isotropic line

Let \(J\) be a Hermitian matrix on \(\mathbb C^n\) and
\(\langle x,y\rangle=x^*Jy\) its pairing, conjugate linear in \(x\). Let
\(u\) be an isotropic vector, \(\langle u,u\rangle=0\), with a companion
\(w\) satisfying \(\langle w,u\rangle=1\); the companion makes the real
normal functional \(x\mapsto\operatorname{Re}\langle u,x\rangle\) surjective.
The Lean results below do not use isotropy; it is the geometric case, in
which the quotient below is the real tangent space of the projectivized
null cone at the line through \(u\).
The real tangent hyperplane to the null cone at \(u\) is the kernel of
this functional (`hyperplane`). A matrix \(X\) with \(X^*J+JX=0\) gives a
vector of this hyperplane by evaluation at \(u\)
(`normalFunctional_mulVec_eq_zero`). Conversely, for every \(x\) in the
hyperplane, a sum of rank-one operators built from \(x\) and \(w\) gives such
an \(X\) with \(Xu=x\) (`exists_skew_mulVec_eq_of_normalFunctional_eq_zero`).
Projectivizing takes the quotient `Tangent` of the hyperplane by its
intersection with the complex line through \(u\) (`line`); for isotropic
\(u\) the whole complex line lies in the hyperplane.

Let \(P\) satisfy \(P^*JP=qJ\) with \(q\) real and \(Pu=u\). Then \(P\)
preserves the hyperplane and the line, and `tangentAction` is the induced
real linear map on the quotient. Now assume moreover that \(J\) is
nondegenerate, \(\det J\neq0\). Cancelling \(\det J\) in the determinant of
\(P^*JP=qJ\) shows that the real determinant of \(P\) on the full space, of
complex dimension \(n\), has absolute value \(|q|^n\). The map \(P\) acts by
\(q\) on the real normal quotient, identified with \(\mathbb R\) by \(w\), and
by the identity on the part of the complex line through \(u\) in the
hyperplane. Multiplying determinants
through the two invariant subspaces gives
`abs_det_tangentAction_mul_abs`:
\[
|\det(\text{tangent action of }P)|\cdot|q|=|q|^n .
\]
Nondegeneracy is needed: for the degenerate form on \(\mathbb C^3\) with
\(J_{12}=J_{21}=1\) and all other entries zero, \(u=e_1\), \(w=e_2\) and
\(P=\operatorname{diag}(1,1,2)\), one has \(q=1\) but the tangent determinant is \(4\).
