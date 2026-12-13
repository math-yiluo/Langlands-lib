# Induction on the number of inversions for spherical integrals

`IsIwasawa.sphericalCFunctionStatement_of_steps` is a reduction of the
spherical intertwining formula in `SimilitudePrincipalSeries` to rank-one
integrals and products of radicals. It uses a matrix model over a finite
family of fields, Iwasawa decomposition, normalization of the opposite
radical by the torus, trivial intersection of the two radicals, unimodularity
of the intertwining radicals and a regular positive lattice element.

For each nonidentity Weyl class it requires a `SphericalStep`. This gives
compact representatives with $n=sn'$, where $s$ inverts only $j$ and $n'$
sends a positive root $i$ to $j$ with unchanged rank-one kind. It includes
the rank-one formula at $s$ and a homeomorphism
$U_{n'}\times U_s\to U_n$ given by $(a,b)\mapsto sas^{-1}b$ that identifies
the compact levels.

Two compact representatives of the same class differ on the right by a
compact torus element, since the matrix centralizer of the torus is the
torus. Normalization of the opposite radical makes their intertwining
radicals equal. The left transformation law of the spherical function
makes the integrands equal, because the inducing character times the half
modulus is trivial on the compact torus. Thus the representative in the
step may be used for the entire Weyl class.

At the identity the radical is trivial and has volume one. Otherwise the
inversion formula of `PrincipalSeriesRootTransport` strictly reduces the
number of inversions. The induction hypothesis applies to both the inducing
character and its absolute value because they give equal parameter norms.
The rank-one convergence inequality also holds for both translated
characters. `hasSphericalIntegral_mul` from `PrincipalSeriesIntertwiningFactorization`
therefore gives convergence and the product of the two scalars, which
`MapsRoot.c_mul` identifies with the required full product. The identity
and the step representatives supply surjectivity, and the Iwasawa spherical
vectors realize the resulting integral formula in normalized induction.
