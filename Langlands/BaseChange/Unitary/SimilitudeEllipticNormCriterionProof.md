# The elliptic norm criterion for unramified unitary similitudes

`unramifiedSimilitudeEllipticNormCriterion` proves
`UnramifiedSimilitudeEllipticNormCriterion`. A regular elliptic element is
a norm exactly when its determinant and multiplier give a norm in the
cocentre. The source is Labesse, *Cohomologie, stabilisation et changement de
base*, Astérisque 257 (1999), Proposition 2.5.3, pp. 61–62.

The forward implication follows by taking determinants in the ambient
matrix conjugacy and using the multiplier equation. For split coefficients,
the base group has general linear and multiplier coordinates. The general
linear component is regular elliptic because a proper standard Levi there
would lift to a proper standard Levi in the similitude group. The general
linear norm criterion supplies its norm preimage, and the cocentre
preimage supplies the multiplier coordinate.

For field coefficients, write \(A\) for the regular algebra, \(\tau\) for
its adjoint and \(\nu\) for the multiplier. The regular element is a unit of
\(A\) and its product with its adjoint is the scalar \(\nu\).
Ellipticity forces \(\tau\) to preserve every maximal ideal by
`SimilitudeModel.regularAdjoint_mem_of_isElliptic`.

The multiplier coordinate of the cocentre preimage gives a unit of the
cyclic algebra with norm \(\nu\). If some component has odd degree, the
base element gives a tensor unit in that component and a scalar correction
ensures that its multiplier has norm \(\nu\). When every component degree
is even, each scalar multiplier has a quadratic norm preimage after
extending the coefficient field. In both cases the component units assemble
to a unit of \(A\otimes_F L\). The étale unitary norm argument corrects it to
one whose cyclic norm is \(\gamma\otimes 1\) and whose product with its
adjoint still has the prescribed scalar multiplier. The tensor matrix map
then gives an upper similitude whose cyclic norm equals the base change
of \(\gamma\).
