# The adelic factorization of the cocenter from its local inputs

The module proves two results in the namespace `Langlands.Global.AdelicGroupPoints`.

## Rational cosets at infinity

`exists_infinite_mul_image_of_denseRange` takes a number field $F$, affine group schemes $G$ and
$T$ over $F$, a homomorphism $f\colon G\to T$ whose map on adelic points
`map F G T f` is open, and the hypothesis that $T(F)$ is dense in $T(F_\infty)$. It shows that
every $y\in T(F_\infty)$ can be written $y = d\cdot f(b)$ with $d\in T(F)$ and
$b\in G(F_\infty)$.

The proof is the argument of
`Langlands.Global.AdelicGroupPoints.exists_infinite_mul_image_of_isTorus`
(module `Langlands.Global.AdelicTorusOpenImage`) with the density hypothesis in place of real
approximation over $\mathbb Q$. The map $f_\infty\colon G(F_\infty)\to T(F_\infty)$ is open by
`isOpenMap_infiniteMap`, so its range $U$ is open. The set of $z$ with $z^{-1}y\in U$ is open and
contains $y$, so by density it contains some rational point $d$; then $d^{-1}y = f_\infty(b)$.

## The factorization

`adelicCocenterFactorization_of_finite_of_infinite` proves
`AdelicCocenterFactorizationStatement` from `FiniteCocenterSurjectivityStatement` and
`TorusInfiniteDensityStatement`.

Let $q\colon G\to C$ be the fppf quotient by the derived subgroup $d\colon D\to G$. The image of
$d$ is represented by $d$ itself, so `IsFppfQuotient.smooth_of_smooth_kernel` shows that $q$ is
smooth, because $D$ is semisimple and hence smooth; $q$ is surjective by the definition of an fppf
quotient. The kernel of $q$ is isomorphic to $D$ (`IsFppfQuotient.kernelIso`), hence simply
connected and connected reductive, hence geometrically connected by
`ConnectedFibreLocus.geometricallyConnected_iff_connectedSpace`.
`geometricallyConnected_of_geometricallyConnected_kernel` then makes $q$ geometrically connected,
and `isOpenMap_of_smooth_surjective_geometricallyConnected` makes
$q\colon G(\mathbb A_F)\to C(\mathbb A_F)$ open.

The Library theorem `exists_mul_map_inv_mem_rationalSubgroup` (module
`Langlands.Global.AdelicOpenImage`) gives, for an open adelic homomorphism that is surjective at
every finite place and meets every rational coset at infinity, an adelic point $b$ of $G$ with
$y\,q(b)^{-1}\in C(F)$ for any adelic point $y$ of $C$. Surjectivity at the finite places is
`FiniteCocenterSurjectivityStatement`, and the condition at infinity is the first result applied
with the density given by `TorusInfiniteDensityStatement` for the torus $C$.
