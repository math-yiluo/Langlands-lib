# No invariant totally isotropic subspace at a simple twisted rotation

For a real isometry $x$ of the even orthogonal space, `HasNoInvariantIsotropicSubspace`
means that a real subspace $W$ on which the bilinear form vanishes identically
must be zero if $xW=W$. `hasNoInvariantIsotropicSubspace_of_regularChartSet`
proves this for every $x$ admitting a chart in `regularChartSet`, for any choice
of plane signs. The proof is internal to the real plane model of
`RealEllipticSignatureStatement` and the eigenvalues of `RealEllipticRegularStatement`.
It uses simplicity of the twisted spectrum itself. Its square may have repeated
eigenvalues.

Write $x$ as rotation by $u$ followed in the product formula by the mirror,
so that $xv=\operatorname{rotate}(u)(\operatorname{mirror}(v))$. On the distinguished
plane $x$ and $x^{-1}$ coincide. On the other planes their multipliers are
$u_i$ and $u_i^{-1}$. Simplicity implies $u_i-u_i^{-1}\ne0$ and pairwise distinct
real traces $t_i=u_i+u_i^{-1}$. For the latter implication the factorization in
`ProductRealRotationTraceSquares` reduces equality of traces to equality up to
inversion.

Given $v\in W$, put $z=(x-x^{-1})v$. Its distinguished coordinate vanishes,
and $(x+x^{-1})^n z$ lies in $W$ with ordinary coordinates $t_i^n z_i$.
Pair it with $z$ using the signed plane form. For each $0\le n<m$ one gets
$$
  \sum_{i=1}^m 2s_i |z_i|^2 t_i^n=0.
$$
The Vandermonde matrix is invertible, so all ordinary coordinates of $z$
vanish. The nonzero differences of the multipliers force the ordinary coordinates
of $v$ to vanish too. Isotropy of $v$ and definiteness of the distinguished plane
now imply $v=0$. This last step also treats $m=0$.
