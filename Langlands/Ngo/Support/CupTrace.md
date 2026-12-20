# Top-degree integration in the proper cup ring

Fix a prime $\ell$ and a separably closed field $K$ of prime characteristic
different from $\ell$. Write $\mathbf 1$ for the constant unit with
$\overline{\mathbb Q}_\ell$ coefficients. For a separated finite type scheme
$X$ over $K$, `CupTateIso ℓ X d i` is an isomorphism
$\mathbf 1_X(d)[i]\simeq\mathbf 1_X[i]$, where $d$ is nonnegative and $i$
is an integer. `CupTraceStatement` first asserts that such choices exist.

For a proper scheme $p:P\to\operatorname{Spec}K$ and such a choice $t$,
`cupTateEquiv` takes a class $x:\mathbf 1_P\to\mathbf 1_P[i]$, composes it
with $t^{-1}$, and uses the unit isomorphism for $p^*$ and the proper
adjunction $p^*\dashv Rp_!$. This gives an additive bijection to
$$
\operatorname{Hom}(\mathbf 1,Rp_!\mathbf 1_P(d)[i]).
$$
Suppose now that $p$ is smooth of relative dimension $d$. With $i=2d$,
`cupTrace` projects the total cup ring to this degree and applies the
bijection. It then uses `cupTraceEnd` to postcompose with the smooth trace
$Rp_!\mathbf 1_P(d)[2d]\to\mathbf 1$ and reads the result in the coefficient
field using `unitEndRingEquiv`.

The rest of `CupTraceStatement` asserts that for **every** choice $t$ this
additive functional is linear for the scalar action `cupScalar`, vanishes on
each homogeneous summand of degree different from $2d$, and takes the value
one on some class in degree $2d$ if $P$ has a $K$-point.

This is a derived auxiliary for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§7.4.1–7.4.3, pp. 117–118. It expresses the trace in the
normalization of group homology on a proper smooth fibre. In the group case
the identity gives the rational point. No compatibility between different
choices of $t$ is asserted.
