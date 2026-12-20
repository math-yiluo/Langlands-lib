# Restriction of a transported Lie class to a Levi

`diagramLeviClasses` proves [`DiagramLeviClassesStatement`](DiagramLeviClasses.md).
Write $H$ for `n.group`, $R$ for `r.group`, $i:R\to H$ for the Levi
inclusion and $f:H\hookrightarrow M$ for the closed embedding. The key
point is to describe the rational locus $W$ in $\mathfrak h(F)$ without
choosing an identification of cocharacter lattices or a rational base point.

## Comparing geometric vectors

Fix the full toral coordinate $z$. By [`diagramToralTransport`](DiagramToralTransportProof.md),
the original torus map gives a vector $Z\in\mathfrak m(K)$ common to all
compatible transports. Consider $u,v\in\mathfrak h(K)$ satisfying
$$
  df(u)=\operatorname{Ad}(ya)Z,\qquad
  df(v)=\operatorname{Ad}(yb)Z,\qquad a,b\in N.
$$
Then $yba^{-1}y^{-1}$ carries $df(u)$ to $df(v)$. The range hypothesis
$f(H(K))=yNy^{-1}$ lifts this conjugator to $c\in H(K)$.
Equivariance gives $df(\operatorname{Ad}(c)u)=df(v)$, and the differential
of a closed embedding is injective by `Lie.targetMapLinear_injective`.
This proves `DiagramLeviClassesProof.conjugate_of_images`.

Consequently $Y\in W$ exactly when some $H(K)$-conjugate $u$ of $Y_K$
satisfies $df(u)=\operatorname{Ad}(ya)Z$ for some $a\in N$. In the forward
direction take the toral image supplied by transport. Conversely, choose
any geometric toral image $v$ for the given identification. Transport
guarantees its existence and the second equation above. The lift $c$ then
carries $u$ to $v$, proving membership. This criterion gives equality of
all the loci even when they are empty.

## Passing to rational representatives

Apply the same transport theorem to $f\circ i$. If $x$ belongs to the
smaller locus $V$, a conjugator $t\in R(K)$ takes $x_K$ to a toral vector
$w$ with $d(f\circ i)(w)=\operatorname{Ad}(ya)Z$. Scalar extension commutes
with $di$, so $i(t)$ takes $di(x)_K$ to $di(w)$. Since $df(di(w))=d(f\circ i)(w)$,
the criterion gives $di(x)\in W$.

Now assume regularity in $H$ and fix $x\in V$. By
[`RegularToralStabilizerStatement`](RegularToralStabilizer.md) the full
centralizer of $di(x)$ is a maximal torus. Thus
[`LeviLieClassesStatement`](LeviLieClasses.md) gives the stabilizer
containment and pullback equality, a cocharacter defining this Levi,
and bijectivity of `leviClassMap`. Its assertion about representatives
uses the geometric orbits based at $x$ and $di(x)$.
[`StableToralClassProof.mem_iff_conjugate`](StableToralClassProof.md)
identifies their rational loci with $V$ and $W$ respectively, by uniqueness
of the tangent vector with the prescribed character values. This step
requires no additional regularity hypothesis in $R$. Rewriting both sets
therefore gives the asserted family of representatives with its original
index type.
