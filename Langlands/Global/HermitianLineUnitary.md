# Unitary groups of Hermitian lines

The isometry equation in `frameLineGroup` from `HermitianNullCoordinates` uses a
coefficient $a$. The definition `AlgebraInvolution.unitary` instead incorporates
the form into the involution. `IsFrameAdjoint` records the algebraic relation
between these descriptions. It requires $a$ to be a unit and
$\sigma(x)a=a\tau(x)$ for every $x$ in the algebra. It applies to $a=1$ with
$\tau=\sigma$ and to a symmetric unit with
$\tau(x)=a^{-1}\sigma(x)a$ by `AlgebraInvolution.hermitianTwist_apply`.

`IsFrameAdjoint.frameLineGroup_eq` replaces $\sigma(g)a$ by $a\tau(g)$ in
$\sigma(g)ag=a$ and cancels $a$. Since $g$ is a unit, $\tau(g)g=1$ is
equivalent to $g\tau(g)=1$, the condition of
`AlgebraInvolution.mem_unitary_iff`. Thus the two subgroups agree inside
the units. `equiv` uses this equality and `continuousEquiv` preserves the
subspace topologies in both directions.

The adjoint relation persists after scalar extension. The proof checks it on
pure tensors by `AlgebraInvolution.baseChange_tmul` and extends by additivity.
For an algebra over the rationals, `extendUnitary` restricts the map
$g\mapsto 1\otimes g$ to the unitary subgroup. Under the identification for a
rational symmetric level, this agrees with `extendFrameLine` from
`HermitianNullDiagonal` since both use the same homomorphism of ambient units.
