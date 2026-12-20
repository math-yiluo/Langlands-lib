# Recovering the scalar on a full inducing class

This module supplies the operator and coefficient arguments in
[AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§1.10, p. 30 and Lemma 6.3.1, pp. 106–107. In the setting of
`PairedExtension` write \(U\) for the GL intertwiner and
\(\epsilon\) for the residual representative.

`Model.scalars` compares \(E_c\) with \(T_c=U\otimes\rho_c(\epsilon)\).
Both intertwine the action with the action conjugated by the lift.
For \(E_c\) this follows by evaluating the inverse-pullback identity
at the image of a Levi element. For \(T_c\) it follows on pure tensors
from GL equivariance and the residual group law. Thus \(T_c^{-1}E_c\)
is an endomorphism of the irreducible admissible external product.
Schur's lemma gives \(E_c=z_cT_c\).

In the even orthogonal case `Model.covariance` applies the transport
equation of `Compatible` to a pure tensor. The residual equivalence
intertwines the action of \(\epsilon\) up to the sign of \(\det s\).
This gives equality of two scalar multiples of the tensor equivalence
from the first model to the determinant partner, first on pure tensors
and then by additivity everywhere. Irreducibility gives a nonzero vector
on which to cancel the equivalence, so the partner's scalar is
\((-1)^{\det s} z_c\).

`Model.trace_compute` substitutes the scalars and uses `PairedTrace`
on a GL test of twisted value one. The remaining weighted character
sum keeps every occurrence. Given its equality with the distribution
at \(s\) on all tests, `recover` takes a test of value one at the marked
full class \(c\) and zero at all others. It cancels the nonzero row
factor and uses the pairing at \(s+s_{\psi_0}\) as a product of the two
pairings. If the first is \(b\) throughout the marked fibre, this gives
\[
   \mathrm{weight}(c)\,z_c=\mathrm{weight}(c)\,b.
\]
Nonvanishing of that weight gives the result.

`Model.actsBy_of_eq` unfolds the two maps on smooth sections. As a
change-of-representative check, `Model.paired_cancel` also treats the
case where the normalized map applies the inverse residual lift to each
value. The two Levi actions cancel and the scalar remains.
