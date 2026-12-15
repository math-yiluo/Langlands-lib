# The multiplicity space of an isotypic unitary action

For actions $\sigma$ on $H$ and $\pi$ on $E$, an `IsotypicProduct` is a
`HilbertProduct H M E` with a unit vector $v$ in $H$ such that the maps
$x\mapsto J(x,r)$ for $r\in M$ are precisely the bounded intertwiners.

## Origin and proof

`exists_product` adapts the multiplicity construction in
`isotypicTraceCompression`. Assume both actions are unitary, $\sigma$ is
topologically irreducible and the intertwiner images have dense linear span.
By `exists_eq_scalar_of_unitary_commute`, each intertwining endomorphism
of $\sigma$ is scalar. Thus `boundedIntertwinerEvaluationIsometry` realizes
the space of intertwiners as a complete subspace of $E$ by evaluation at $v$.
The tensor map evaluates the corresponding intertwiner at an arbitrary vector.
For intertwiners $D,T$, the operator $D^*T$ is scalar, and evaluation at $v$
identifies that scalar with the inner product of the multiplicity vectors.
This gives the product inner product formula.

For a surjective map $\theta$ of the acting group to itself, suppose a
unitary $U$ and a bounded $Y$ intertwine the actions of $g$ with those of
$\theta(g)$ on $H$ and $E$ respectively. Then $YT U^{-1}$ is again an
intertwiner for each $T$. `residual_apply` proves
$$YJ(x,r)=J(Ux,Br),\qquad B=J(v,\cdot)^*YJ(U^{-1}v,\cdot).$$
Indeed, `extract` computes the adjoint on pure tensors, so the displayed
formula for $B$ recovers the multiplicity vector of the new intertwiner.
For the identity twist `compress_apply` gives the action of a commuting
operator on the multiplicity space.
