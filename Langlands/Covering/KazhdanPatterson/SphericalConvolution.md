# Spherical convolution with a central character

Let \(K\) be a subgroup of \(G\), \(\zeta \colon C \to G\) a homomorphism
with central image, and \(\chi \colon C \to \mathbb C^\times\) a character.
`IsRightSpherical` expresses right \(K\)-invariance and left
\(\chi\)-equivariance along \(\zeta\). The action `sphericalHeckeAction`
sums \(\phi(x) f(gx)\) over the left cosets \(xK\zeta(C)\). In
`sphericalSummand_eq_of_mk_eq`, replacing \(x\) by \(xk\zeta(c)\)
multiplies the factors by \(\chi(c)^{-1}\) and \(\chi(c)\), respectively.
For \(k\in K\), reindexing by \(x \mapsto kx\) gives right \(K\)-invariance
of the result. Central equivariance follows from that of \(f\).

For compact open \(K\) in a topological group, `finite_support_on_quotient`
proves that a spherical Hecke function has finite support on the quotient.
The quotient is discrete, and the image of each supporting cell \(Ks\zeta(C)K\)
is the compact image of \(K\) under \(p \mapsto psK\zeta(C)\).

In `sphericalConvolution_mem`, convolving \(\phi\) and \(\psi\) amounts
to acting by \(\phi\) on \(x \mapsto \psi(x^{-1})\) and inverting the
argument of the result. This yields left invariance and central
equivariance. Right invariance follows termwise from \(\psi\). Every
nonzero convolution value has a nonzero summand, so its cell admits a
representative of the form \(xy\) with \(x\) and \(y\) drawn from the
finite quotient supports.

`sphericalHeckeAction_convolution` interchanges the finite sums and
reindexes the inner quotient by \(y \mapsto xy\). Independence of the
representative then identifies the two actions.

These are finite-sum forms of the spherical convolution and the action
underlying the spherical eigenvalue in D. Kazhdan and S. J. Patterson,
*Towards a generalized Shimura correspondence*, Advances in Mathematics
60 (1986), 161–234, §3, Theorem 3.3 and Proposition 3.5.
