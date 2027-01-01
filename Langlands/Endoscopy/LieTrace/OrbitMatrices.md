# Coordinates on the span of a parabolic line orbit

`OrbitMatricesStatement` is an internal linear algebra lemma for the matrix
cutoffs in the Lie algebra trace formula. Its application is to a representation
with a distinguished coordinate line stabilized by a parabolic subgroup. In
`MatrixRepresentation.exists_maximalParabolic_orbitPairing_gap`, the gap between
the two weights is available when the corresponding off-line coordinate of
some translate of the vector is nonzero. Restricting to the span of those
translates allows use of precisely that condition.

Let $\rho$ be a group representation by finite invertible matrices over a
normed field, with continuous matrix entries. Let $K$ be a compact subgroup,
and let $e_j$ be a coordinate vector. Then there is a continuous matrix action
$\sigma$ in positive dimension with split inclusion $U$ and retraction $V$
such that

$$
 VU=1,\qquad U\sigma(g)=\rho(g)U,\qquad \sigma(g)=V\rho(g)U.
$$

The image of $U$ is exactly the span of the vectors $\rho(g)e_j$. The
projection $UV$ fixes $e_j$. In particular, each nonzero entry $U_{rs}$
requires some $g$ with $\rho(g)_{rj}\ne 0$. The entries of $\sigma(k)$
and of its inverse have norm at most one for $k\in K$. The conclusion is a
bound on entries over a general normed field. Over an ultrametric field this
bound ensures that the matrices act isometrically for the maximum norm.

The statement does not require a parabolic or algebraicity of the
representation. The explicit formula with $U,V$ keeps track of the original
matrix entries after the change of coordinates.
