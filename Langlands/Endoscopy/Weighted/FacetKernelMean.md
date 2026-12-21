# The height increment in a Levi test

`Inherited.Parabolic.kernelTest` is the probability-normalized test of
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §5.3(6), p. 1789. An enclosing chart is allowed
so that one can keep recording the original finite action during descent.

Let \(K\) be the averaging compact, \(y\) an element of a Levi compact
mapping into \(K\), and \(\rho\) the permutation on the enclosing grade.
Denote by \(H_Q,H_{Q'}\) the two valuation heights and suppose
\(H_Q=\pi\circ H_{Q'}\). Let \(p(H',\tau)\) be the probability of
\((H_{Q'}(x),\rho(x))=(H',\tau)\) for \(x\) in \(K\).
For a family \(\psi\) of tests on the Levi grade and a function \(u\)
on the smaller parabolic's height space, the new test at \(H,\sigma\)
evaluated on \(z\) is

\[
 \sum_{H',\tau}p(H',\tau)\,
 \psi(\pi H',\sigma^{-1}\tau)(\operatorname{pull}(\sigma^{-1},z))
 u(H'-H).
\]

Here `pullAction` recovers the action on the Levi grade for permutations
arising from the Levi compact. `mean` implements the finite sum.
`kernelTest_eq` gives equality of these tests across two realizations
assuming equality of all the joint masses.

`integral_kernelTest` identifies the inflation at \(X\) of the new test
with parameters \(H_{Q'}(y),\rho(y)\) with

\[
 \frac1{\operatorname{vol}(K)}\int_K
 \operatorname{rea}(\psi(H_Q(x),\rho(x)))(\operatorname{Ad}(y^{-1})X)
 u(H_{Q'}(yx)-H_{Q'}(y))\,dx .
\]

The hypotheses require compatible coordinates for the composite inclusion,
the indicated height projection, and a lift of the image of \(y\) to the
Levi of \(Q\) with zero valuation height. The integral can use any function
with the displayed values on \(K\).

The proof translates \(x\) to \(y^{-1}x\) by left invariance of Haar
measure. The zero height condition and `heightVector_mul_zero` preserve
the original height under this translation. `trans_action` composes the
two inclusions, and `inflate_action` moves the inverse action of \(y\)
onto the test. On the lattice `integral_mean` gives the displayed sum
at the reduction of \(X\). Off the lattice the translated integrand and
the inflated test vanish.
