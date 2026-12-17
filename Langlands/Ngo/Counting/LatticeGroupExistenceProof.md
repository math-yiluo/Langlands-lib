# A finite type quotient by a component lattice

`Langlands.Ngo.Counting.latticeGroupExistence` proves
`LatticeGroupExistenceStatement`. This is the group quotient used in the
counting setup of Ngô §8.1 as formulated in
[`LatticeGroupExistence`](LatticeGroupExistence.md). Let $G$ be a commutative
group scheme locally of finite type over the finite field $k$. Let $D\to G$
be the given discrete subgroup and $L$ its image on geometric points. Under
the component lattice hypothesis the proof constructs a commutative group
scheme $Q$ of finite type over $k$ and a homomorphism $G\to Q$ representing
the fppf quotient by translations by $D$.

## Choosing the origins

Write $M=G(\bar k)$, $N=G^0$ and $c:M\to A=M/N(\bar k)$. The proof uses
`neutralPoint` for quasi-compactness of $N$ and torsion of $\ker c$,
`finiteFieldPoint` for periodicity of geometric points, and `pointComponents`
for the component projection with its Galois action. The open inclusion of
$N$ is monic, so it gives both commutativity of $N$ and injectivity on points.
`neutralLangPower` applies [`langPower`](LatticeGroupExistence/Lang.md) to
$N$ and transfers the equation along the inclusion. This solves the Lang
equation for every positive power of geometric Frobenius on $\ker c$.

[`existsOrigins`](LatticeGroupExistence/Origins.md) constructs a Frobenius-
equivariant section of the set map $M/L\to B=A/c(L)$. For an orbit of length
$d$, a lift of its initial element can be adjusted by a neutral point using
Lang's map for $\sigma^d$. The adjusted lift returns to itself modulo $L$.
Taking every representative of each chosen class gives a periodic set of
origins with one point in each geometric component. Torsion-freeness of $L$
and torsion of $\ker c$ give uniqueness. The set $B$ is finite by the
finite-index hypothesis.

## Passing to schemes and to sheaves

`represent` uses [`existsRealization`](LatticeGroupExistence/Cycles.md) to
turn the origins and $B$ into étale schemes $P$ and $C$ over $k$, with maps
$P\to G$ and $P\to C$. The second scheme is quasi-compact. By
[`ofOrigins`](LatticeGroupExistence/Model.md), translation gives an
isomorphism $P\times N\simeq G$, and the projection to $Q=C\times N$ is
étale and surjective. The product describes the underlying scheme. Its group
law comes from descent.

The [étale comparison](LatticeGroupExistence/Etale.md) proves the orbit
condition on arbitrary tests, including nonreduced schemes, by identifying
$D\times G$ with $G\times_Q G$. The [descent argument](LatticeGroupExistence/Descent.md)
constructs the group operations on $Q$ and proves the coequalizer property in
fppf sheaves. In particular the projection itself need not be quasi-compact.
The construction concerns translation on $G$ and makes no representability
claim for an action on a separate scheme.
