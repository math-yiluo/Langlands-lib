# Rational descent of a geometric fixed coset

`tameTransport` proves `Langlands.Stabilization.Singular.TameTransportStatement`.
This is the descent step for the integral conjugacy argument in Kottwitz,
*Stable trace formula: elliptic singular terms*, Proposition 7.1, pp. 385–387
(`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`).
The statement treats a finite order automorphism $\alpha$ of a connected
reductive group $G$ over a characteristic-zero nonarchimedean local field
$F$. The order divides a positive integer prime to the residue characteristic,
and the automorphism extends to the given reductive integral model $M$.

Let $D$ be the connected fixed group with the specified closed inclusion
$i$ and let $j$ be the inclusion on separable closure points. By
`exists_reductive_neutralFixedModel` with `finiteFixedReductive`, there is a
reductive integral model $N$ of $D$ with a compatible closed immersion in $M$.
Its integral points over $F$ are the preimage of those of $M$. By
`geometricFixedCoset` the same holds over the maximal unramified extension.
Write $K$ for the latter integral subgroup of $M$ viewed in $G(F^{\rm sep})$.
For $x^{-1}\alpha(x)\in K$ this theorem writes $x=j(d)k$ with $k\in K$.

Suppose $j(D(F^{\rm sep}))x$ is Galois stable. Choose the common Frobenius
lift $s$ of `unramifiedUnitLang` for $M$ and $N$. Equivariance of $j$ and
$s(x)x^{-1}\in\operatorname{im}j$ give $s(k)k^{-1}=j(z)$ for some
$z\in j^{-1}(K)$. The Lang equation $s(y)^{-1}y=j(z)$ in $K$ has solution
$y=k^{-1}$, so the reversed product of the conjugates of $j(z)$ is trivial
for some positive period. The map $j$ intertwines $v\mapsto s(v)z$ with
$w\mapsto s(w)j(z)$. Its injectivity therefore gives the same period for
$z$. The Lang criterion in $j^{-1}(K)$ supplies $b$ with $s(b)^{-1}b=z$.
Hence $k'=j(b)k$ is fixed by $s$ and lies in $K$. Every Galois conjugate of
$k'$ is an iterate of $s$ on $k'$, so $k'$ is Galois fixed. This is the
argument of `correct_integral_coordinate`.

Affine Galois descent gives $k'\in G(F)$ and the rational preimage assertion
of `unramifiedUnitLang` puts it in $M(\mathcal O_F)$. Now
$x=j(db^{-1})k'$. Conversely, such a decomposition with rational integral
second factor implies the Galois stability by equivariance of $j$.
