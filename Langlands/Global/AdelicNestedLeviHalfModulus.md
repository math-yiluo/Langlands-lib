# Half moduli for a parabolic inside a Levi

For \(L\le J\), the half modulus of \(P_L\) restricted to \(P_L\cap M_J\) is the product of the half modulus of the parabolic inside \(M_J\) and the half modulus of \(P_J\) on the same points. This is the determinant identity behind the two successive normalizations in Delorme’s (3.5)–(3.6). [On the spectral theorem of Langlands, §3.3, p. 14](https://doi.org/10.1016/j.aim.2023.109107)

`multiplicationLieEquiv` takes a scheme multiplication isomorphism and restricts it to dual-number points reducing to the identity. The component maps of the multiplication isomorphism reduce to the identity together, giving the inverse on the two Lie kernels. Conjugation by the first factor preserves both Lie summands when it acts on the second factor. `det_adjoint_of_multiplication` computes the determinant as the product of the two diagonal determinants.

For `nestedLeviHalfModulus`, apply this calculation to \(P_L=(P_L\cap M_J)U_J\) and \(P_J=M_JU_J\). On \(U_J\) the two conjugation actions coincide after mapping the parabolic in the Levi into \(M_J\). The adjoint determinant of \(M_J\) is \(1\) by reductivity. The determinant identity gives the identity of normalized idele norms, and positive square roots give the half moduli.
