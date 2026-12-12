# The single Jacquet coordinate and local factors

This module derives the local factorization used for the rank-two Whittaker expansion in Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120. The inversion set of the long Weyl element has just the root `(0,1)`. With the corresponding coordinate equal to the adele \(Y\), the simple-root sum is \(Y\).

`tensor_char` writes \(\psi(-Y)\) as the product of its single-place restrictions on the negative local coordinates. Continuity supplies a finite set such that the character kills adeles zero there and integral elsewhere. Enlarge the set to contain the nonintegral coordinates of \(Y\) and all nontrivial local character values. Subtraction of the indicated single-place adeles then leaves an element of the kernel.

`upper_component` identifies the prescribed local lift with the component of the restricted unipotent lift. Membership in the given local subgroup puts it in the canonical lifted unipotent, and the projected upper entry determines the underlying unitriangular matrix. `weyl_scalar` compares the inverse rational Weyl lift with the image of the supplied restricted Weyl family. Their projections agree, so the discrepancy is a central root of unity \(a\).

For a section \(G\) on which this discrepancy acts by \(c\), `jacquet_tensor` expresses the global integrand as \(c\) times the tensor of
\[
 b\longmapsto \psi_v(-b)\,\varphi_v(y_v w_v u_v(b)x_v).
\]
The central element commutes past the diagonal lift. Normalization on the lifted levels and integrality of the unipotent lift at tame places give the required cofinite normalization.

`combine` uses the measure-preserving equivalence between the one-coordinate product and the adeles. For every right translate, continuity of the global section and integrability of its Jacquet integrand transfer to this tensor since \(c\ne0\). In `aux_exists`, change the translate at the finitely many places where a factor vanishes at zero, using that each local section is nonzero somewhere. `multipliable` applies with this auxiliary tensor. `integral_eq` then evaluates the integral for the original translate with the Haar comparison constant and the finite and infinite place products.
