# Proof that adjoint translates of a transversal slice fill a neighbourhood

`Langlands.Endoscopy.Weighted.RationalLie.adjointSlice` proves
[`AdjointSliceStatement`](AdjointSliceNeighbourhood.md). Let $F$ be a
nonarchimedean local field of any characteristic and $G$ a smooth affine
group scheme over $F$, locally of finite type. Let $y\in\mathfrak g(F)$ and
let $V\subseteq\mathfrak g(F)$ be a subspace containing $y$ with
$V+\operatorname{im}(\operatorname{ad}y)=\mathfrak g(F)$. Then for every
neighbourhood $M$ of $y$, the set
$\{\operatorname{Ad}(g)v\mid g\in G(F),\ v\in V\cap M\}$ is a neighbourhood
of $y$.

The proof reduces to the localized slice lemma
[`Langlands.GroupScheme.Lie.exists_open_sliceImage_nhds`](../../GroupScheme/Lie/LocalizedSliceImage.md)
in finite Lie coordinates.

## Coordinates

`Lie.finiteCoordinates G` gives a linear isomorphism
$e\colon\mathfrak g(F)\to F^n$ (`Lie.coordinateEquiv`). Let
$\rho$ be the adjoint matrix representation `Lie.adjointRepresentation`.
In particular $\mathfrak g(F)$ is finite-dimensional. Choose a basis
$b_1,\dots,b_m$ of $V$ (`Module.finBasis`) and let $B\in F^{n\times m}$
have columns $e(b_j)$. Then $Bt=e\bigl(\sum_j t_jb_j\bigr)$, and
$Bt_0=e(y)$ for the coordinate vector $t_0$ of $y$.

## Transversality

Let $v\in F^n$. By hypothesis $e^{-1}(v)=w+[y,x]$ with $w\in V$ and
$x\in\mathfrak g(F)$. By `Lie.adjointKernelDifferential_mulVec`, the
tangent matrix of $\rho$ at $-x$ sends $e(y)$ to
$e([-x,y])=e([y,x])$. With $t'$ the coordinate vector of $w$ this gives
$$\rho(-x)\,(Bt_0)+Bt'=e([y,x])+e(w)=v,$$
which is the transversality hypothesis of the slice lemma.

## Topology

The field $F$ is normed by `LocalGalois.localNormedField F`. That norm
induces the given topology of $F$ (the equality holds by definition,
`localNormedField_topology`), and $F$ is complete for it
(`localNormedField_complete`). The Lie algebra carries the module topology
`actualDescentLieTop`. The file also enables `actualDescentLieContinuousAdd`,
the continuity of addition for that same topology. Linear maps between
finite-dimensional spaces with their module topologies are continuous
(`IsModuleTopology.continuous_of_linearMap`). So $e$ is continuous, and
$$N=\{t\in F^m\mid e^{-1}(Bt)\in M\}$$
is a neighbourhood of $t_0$.

## Conclusion

The slice lemma gives an open $U\subseteq F^n$ containing $e(y)$, so
$e^{-1}(U)$ is an open neighbourhood of $y$. Let $e(z)\in U$. Write
$e(z)=\rho(g)(Bt)$ with $t\in N$, and put $v=\sum_jt_jb_j$. Then
$v\in V$, and $v=e^{-1}(Bt)\in M$. Let $\gamma$ be the rational point
corresponding to $g$ under `AffineWeil.sectionsCoeffEquiv`. The rational
adjoint action is defined through that equivalence. By
`Lie.adjointRepresentation_affineAction`,
$$e(\gamma\cdot v)=\rho(g)\,e(v)=\rho(g)(Bt)=e(z),$$
so $\gamma\cdot v=z$. Hence $e^{-1}(U)$ lies in the set of the statement.
