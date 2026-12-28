# The orbital integral calculation in twisted unit descent

`OrbitalDescentStatement` isolates the analytic argument in the corollary of
Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §5.8, pp. 68–69
of the manuscript. It concerns a single rational strongly regular point
and the integral before discriminant normalization. The quotient uses the
rational points \(Z\) of the **neutral** centralizer of the point.

In the intended application the point is \(p=\exp(X_Z+X_{SC})\eta\),
\(H=G_\eta(F)\), `x` is \(X_Z\), and `X` is \(X_{SC}\) with the adjoint
action of \(H\). The statement allows any closed intermediate subgroup
containing \(Z\) and any action with `X` fixed by \(Z\). The sets `Lz`
and `L` play the roles of the two summands in the integral Lie lattice.
`lieUnitOrbit` descends \(h\mapsto\omega(h)1_L(h^{-1}X)\) to \(Z\backslash H\)
using the stabilizer hypothesis and triviality of the character on \(Z\).

The geometric inputs are

* \(g^{-1}p g\in\widetilde K\) implies \(g\in HK\),
* for \(h\in H\), membership of \(h^{-1}p h\) in \(\widetilde K\)
  is equivalent to \(x\in L_z\) and \(h^{-1}X\in L\).

Twisted conjugation and the coset characteristic function use the source
chart of `SourceLevel`. Both \(K\) and \(K\cap H\) have mass one, and the
Haar measures on the two realizations of \(Z\) agree under inclusion.
All quotient measures satisfy the Weil formula. With these hypotheses
the conclusion is

\[
\int_{Z\backslash G(F)}\omega(g)1_{\widetilde K}(g^{-1}p g)\,dg
 =1_{L_z}(x)\int_{Z\backslash H}\omega(h)1_L(h^{-1}X)\,dh.
\]

The right integral is asserted to converge absolutely when \(x\in L_z\).
For \(x\notin L_z\) the statement only asserts the identity, with the
right side zero. This formulation follows by integrating in stages over
the image of \(K\) in \(H\backslash G(F)\) and using right \(K\)-invariance.
It leaves the geometric support assertion of §5.7(i) and the Lie lattice
interpretation of the exponential as hypotheses.
