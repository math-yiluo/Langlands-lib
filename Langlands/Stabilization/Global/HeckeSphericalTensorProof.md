# Pure tensors in the spherical space

`heckeSphericalTensor` proves [HeckeSphericalTensorStatement](HeckeSphericalTensor.md).
Let $J$ be the kernel of projection to the places in $S$, and let
$K$ be `B.unitSubgroup`, whose underlying set is `B.outsideUnits`.
We construct the map in [TestAction.PureTensors](HeckePureTensors.md)
by normalizing the given intertwiner and showing that its image spans a
dense subspace of the $K$-fixed vectors.

## Normalization

Let $T$ be the nonzero multilinear map supplied by `OccursAt`. Freeze all
variables except $v$ at two possibly different tuples to obtain linear
maps $L,M$. By equivariance and unitarity the form $\langle Lx,My\rangle$
is invariant under simultaneous action by $P_v$. Unitarity of $P_v$ then
implies that $L^*M$ commutes with this action. Applying
Schur’s lemma (`exists_eq_scalar_of_unitary_commute`) and evaluating at a unit vector
$u_v$ determines the scalar as $\langle Lu_v,Mu_v\rangle$.

Choose such a unit vector for each $v$. Induction on the set of coordinates
where two tuples $a,b$ are allowed to differ from $u$ gives

$$
\langle T(a),T(b)\rangle=\|T(u)\|^2\prod_v\langle a_v,b_v\rangle.
$$

If $T(u)=0$, taking $a=b$ would force $T=0$. Division by $\|T(u)\|$
therefore gives the desired pairing and preserves both equivariance and
fixedness.

## Density in the fixed vectors

Write $W$ for the closed span of the normalized tensors. It consists of
$K$-fixed vectors, since it lies in the closed kernel of $R(k)-1$ for
each $k\in K$. Split any fixed vector as the sum of its projection onto
$W$ and an orthogonal remainder $z$. Thus $z$ is also fixed.

For $g\in J$, choose a finite transversal for
$KgK/K$ by `exists_isDoubleCosetTransversal`. Here $K$ is compact by
`HeckeOutsideHaarStatement` applied with trivial central subgroup. The
same hypothesis identifies `B.integralOff` with the open support of the
outside unit, and $K=J\cap \mathrm{integralOff}$. For any tensor $y$, the pairing
$\langle z,R(a)y\rangle$ is constant on $KgK$ by unitarity and fixedness.
For the transversal $s$, the spherical character equation gives

$$
 |s|\,\langle z,R(g)y\rangle
 =\left\langle z,\sum_{a\in s} R(a)y\right\rangle
 = c(g)\langle z,y\rangle=0.
$$

Since $g\in KgK$, the transversal is nonempty, so the pairing vanishes at $g$.

By `finiteSetDecomposition` and `commute_finiteSetInsertion`, every
adelic element can be written as $j\,i(h)$ with $j\in J$ and $i(h)$ the
insertion of the displayed factors. By equivariance $R(i(h))$ takes a
tensor to a tensor. Consequently $z$ is
orthogonal to every translate of one nonzero tensor. The vectors whose
translates are all orthogonal to $z$ form a closed invariant subspace
containing that tensor. By irreducibility this is the entire space, so
$z=0$ as required.
