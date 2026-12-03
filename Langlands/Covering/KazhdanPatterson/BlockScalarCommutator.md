# Commutator characters of block scalars

For a block \(a\) of size \(r_a\), let \(s_a(\nu)\) be the scalar \(\nu\) in that
block and the identity elsewhere. If \(g\) in the standard Levi has block
determinants \(d_b\) and \(d=\prod_b d_b\), then `blockScalarCommutatorUnit` is
the homomorphism \(g\mapsto d^{r_a(2c+1)}/d_a\).

Under the torus law on the twisted block cocycles and skew symmetry of \(H\),
`blockLeviCocycle_centralCommutatorCharacter` computes the commutator character
of \(s_a(\nu)\) as \(g\mapsto H(\nu,d^{r_a(2c+1)}/d_a)\). The comparison of
homomorphisms reduces to elements supported in one block. In block \(a\) it
uses the scalar commutator formula with exponent \(r_a(2c+1)-1\). On another
block it uses the cross ratio of the two cocycle values, with exponent
\(r_a(2c+1)\) after evaluating the determinant of the scalar matrix.
[Kaplan–Lapid–Zou, (4.3b) and (4.3d), p. 1062](https://doi.org/10.1090/ert/659)

`centralCommutatorHom` packages the multiplicativity of the commutator character
in a central base point. `coveredLeviCentralLift` maps the canonical lift of
such a point for the block cocycle into the ambient cover. The comparison
identifies the coefficient inclusions, so
`commutatorElement_coveredLeviCentralLift` expresses the resulting commutator
in the ambient covered Levi by that same coefficient. General block scalars
are products of their single-block components.
