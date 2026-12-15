# Spherical convolution on an ordinary adelic Borel section

`IsOrdinarySectionAt v z φ` imposes two conditions on a scalar function on
$\mathrm{GL}_2(\mathbb A_K)$ at a single finite place. Left translation of
the argument by an upper triangular matrix multiplies the value by the
normalized character `sectionCharacter`. Right multiplication by an integral
invertible matrix leaves it unchanged. The local analogue is
`IsSphericalBorelSection`.

The multiplier uses the square root of the Borel modulus times the product of
the two unramified characters on the diagonal, with uniformizer values
$z_0,z_1$ in that order. Both valuation and residue cardinality come from the
canonical local field data of the spherical Hecke algebra. `sectionPlace` is
the inclusion at that place through the finite adeles. There are no assumptions
on the other places or on the norms of the two values.

These are internal definitions for applying the ordinary outside tests in
`KPRankTwoOrdinaryMoments` to the principal series. They use the scalar
normalized induction of `UnramifiedPrincipalSeries`.

## Action of the spherical algebra

For every spherical test $f$, `IsOrdinarySectionAt.integral` gives
$$
\int f(g)\,\varphi(x\,\iota_v(g))\,dg
  = \operatorname{eval}_v(z)(f)\,\varphi(x).
$$
The integral assigns mass one to the spherical subgroup.

Locally the transformation laws give a smooth vector with an open uniform
stabilizer. On the fixed space the standard elements act by the scalars of
`Eigenvalues.ofTuple z` by `corner_scalarPrincipalSeries_eq_smul`. The
algebra homomorphisms for the corner action and scalar evaluation therefore
agree on the generated subalgebra. `sphericalHeckeGeneration` brings every
test into this subalgebra after multiplication by a power of the last
standard element. Its image is a unit, so cancellation gives agreement on
all tests. Evaluation at an arbitrary point is linear, and
`PairedHecke.functional_corner` expresses this evaluation as the local integral.

For the adelic calculation, write $x=\iota_v(a)y$ where $a=x_v$. The
$v$-component of $y$ is trivial, hence $y$ commutes with the image of
$\iota_v$. Consequently $g\mapsto\varphi(\iota_v(g)y)$ satisfies both local
transformation laws. Its local integral at $a$ is the required adelic one.
