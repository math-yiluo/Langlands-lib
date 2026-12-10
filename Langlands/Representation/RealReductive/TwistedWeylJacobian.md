# The transverse determinant and the characteristic coefficient

Let `L` be a real-linear automorphism preserving a bilinear form `B` such that
`B(x,x) = 0` implies `x = 0`, and let `W` be the fixed subspace of `L`. The map `1 − L`
induces an invertible endomorphism of `V/W`. In fact, if `y = (1 − L)x` is fixed by `L`,
then `B(y,y) = B(x,y) − B(Lx,Ly) = 0`, so `y = 0` and `x ∈ W`.

`transverseDet_eq_abs_coeff` compares this endomorphism with the one induced by `1 − L⁻¹`.
The two differ by multiplication by the quotient operator `−L⁻¹`. Its absolute determinant
is one by invariance of `B` and the determinant factorization through `W`, where `L⁻¹`
is the identity. Evaluating the characteristic polynomial of `1 − L` via determinant
factorization gives a factor `X ^ dim W` and the characteristic polynomial on the quotient.
The absolute coefficient in degree `dim W` is therefore the absolute transverse determinant.

This is the linear algebra relating the characteristic coefficient to the normal Jacobian
of Waldspurger, arXiv:1205.1100v2, §4.1, printed pp. 102–103.
