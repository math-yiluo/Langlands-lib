# Cocharacter quotients on monodromy strata

`Langlands.Ngo.Hitchin.componentSheaves` proves `ComponentSheavesStatement`.
The two systems of relations in [ComponentSheaves](ComponentSheaves.md)
model the quotients $\Pi'$ and $\Pi$ of Ngô §§5.5.2–4. The proof uses the
supplied subgroup labels and the assignment $W_0(\kappa)$. Identifying
these sheaves with geometric Picard component groups is a separate step.

Write $p = F \circ S.\mathrm{label}$ for the label on scheme points.
For $P=(I,W)$ write $R(P)=\ker(M\to M_W)$ and let $D(P)$ be the common
kernel of the $W$-fixed characters $\kappa$ with $I\le W_0(\kappa)$.
By `cocharacterRelations`, both families are monotone and $R(P)\le D(P)$.

## One argument for both quotients

Take any monotone family $N$ containing $R$ pointwise. The last clause of
`etaleStratumNeighborhood` gives openness of each relation in $N\circ p$.
It also identifies the intersection of the relations over a small étale
object of type $P$ with $N(P)$. In particular the quotient for single
representatives there is $M/N(P)$ before sheafification.

By `etaleRelationQuotient` the projection onto the associated sheaf is
an epimorphism. At a geometric point over $x$, taking germs of constant
representatives gives a surjection with kernel $N(p(x))$. For any
$f:Y\to X$ of constant label $P$, one has $N(p(f(y)))=N(P)$ at every
$y$. The constant case of `etaleRelationBaseChange` now identifies the
inverse image with the constant sheaf of $M/N(P)$, respecting the map
from $M$.

For finiteness, use the identity étale object of $X$ pointed by the given
geometric point. Put $P=p(x)=(I,W)$. If $M^W=0$, the integral criterion
of `coinvariantFiniteness` gives finiteness of $M_W$ since $W$ is finite.
The first isomorphism theorem for the surjective coinvariant projection
identifies $M/R(P)$ with $M_W$. As $R(P)\le N(P)$, the germ map descends
to $M/R(P)$ and remains surjective. The stalk is therefore finite.

## Comparison

Apply this argument first to $R$ and then to $D$. Their pointwise
inclusion gives $R\circ p\le D\circ p$. The enlargement clause of
`etaleRelationQuotient` for these two open systems gives the unique
epimorphism $\Pi'\to\Pi$ whose composite with the first projection is
the second projection.
