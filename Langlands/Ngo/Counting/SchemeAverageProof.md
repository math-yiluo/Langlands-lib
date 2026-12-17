# From twisted scheme points to the component average

`Langlands.Ngo.Counting.schemeAverage` proves
[`SchemeAverageStatement`](SchemeAverage.md). Write $P=G(\bar k)$,
$M=X(\bar k)$ and $c:P\to B$ for the quotient by the image of
$G^0(\bar k)$. Geometric Frobenius acts by $\sigma$ on $P$ and $\tau$
on $M$. The scheme action gives $\tau(hx)=\sigma(h)\tau(x)$ by
`geometricAction_frobenius`.

## A common period for all solutions

The [component comparison](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md)
gives finiteness of $B$ since $G$ is quasi-compact over $k$. Each
$q\in P$ therefore has a positive power in $\ker c$. This kernel is
torsion by the [neutral point theorem](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md),
so $q$ itself has finite order.

Fix $p\in P$ and put $M_p=\{x\in M:p\tau(x)=x\}$. In `finiteFixedTwist`,
induction starting at $q_0=1$ and taking $q_{i+1}=p\sigma(q_i)$ gives
both identities

$$
 q_i\tau^i(x)=x, \qquad
 \sigma^i(p)\tau(\tau^i(x))=\tau^i(x) \qquad(x\in M_p).
$$

For the induction step, apply $\tau$ to both identities. Acting by $p$
on the first then gives $q_{i+1}\tau^{i+1}(x)=p\tau(x)=x$. The second
already has the required form at $i+1$. The product
$q_i=p\sigma(p)\cdots\sigma^{i-1}(p)$ for $i>0$ is independent of $x$.

The [finite-field point theorem](../../AlgebraicGeometry/PointTopology/FiniteFieldProof.md)
for $G$ supplies $n>0$ with $\sigma^n(p)=p$. The second identity then
says $\tau^n$ preserves $M_p$. Applying the first repeatedly within $M_p$
gives $q_n^j\tau^{nj}(x)=x$. Take $m>0$ with $q_n^m=1$. The inclusion of
$M_p$ into the fixed set of $\tau^{nm}$ proves finiteness by the same
finite-field point theorem for $X$. This gives one exponent for the whole
locus, even when it is empty.

## The neutral factor and the choice of lifts

The component comparison supplies a surjection $c$ and an automorphism
$\sigma_B$ of $B$ with $c\sigma=\sigma_B c$. The neutral point theorem
also gives surjectivity of $h\mapsto h\sigma(h)^{-1}$ on $\ker c$ and a
bijection from the finite set $G^0(k)$ to $(\ker c)^\sigma$.

Choose a section of $c$ and apply [`componentAverage`](ComponentAverage.md)
to obtain finiteness of the groupoid, meaning finitely many isomorphism
classes and finite automorphism groups. Now apply that theorem to an
arbitrary section $s$. For any $b=c(p)$ the assumed character condition
gives $\kappa(\sigma_B b)=\kappa(c(\sigma p))=\kappa(b)$. Surjectivity
thus gives the required invariance on all components. The proofs of
groupoid finiteness agree by proof irrelevance. Substitution of the
cardinality of the fixed kernel gives

$$
 |G^0(k)|\sum_{[(x,p)]}\frac{\kappa(c(p))}{|\operatorname{Aut}(x,p)|}
 =\frac{1}{|B|}\sum_{b\in B}\kappa(b)|M_{s(b)}|.
$$

This is the counting step in the conventions of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§8.1.3–6, pp. 136–138. The character is
evaluated on the twist in $p\tau(x)=x$. The comparison with a cohomological
trace in Proposition 8.1.6 is separate.
