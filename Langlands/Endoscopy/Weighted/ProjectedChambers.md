# Projecting a centralizer height system to a finer arrangement

`ProjectedChambersStatement` gives the projected reference heights for
[descent of the modified weight](FaceDescent.md). This geometric lemma
is derived from the separating wall argument of Arthur, *The local
behaviour of weighted orbital integrals*, §4, proof of Lemma 4.1,
pp. 240–241. Its use is in comparing the heights in §6, (6.1)–(6.2),
pp. 250–252, for the modification in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195.
The module states the lemma without proof.

Use root sets $R',R$ and respective Levi spaces $b,a$ in one Euclidean
space, with $b\subseteq a$. Every root of $R$ with nonzero restriction
to $b$ must restrict to a multiple of the restriction of a root of
$R'$. This allows additional walls for $R'$ on $b$. In particular
$b$ need only be a Levi space for $R'$.

Let $H$ be an $a$-valued system with $-H$ positive orthogonal for $R$.
There exists a $b$-valued system $T$ with $-T$ positive orthogonal for
$R'$ and [`HeightsUnder`](CentralizerWeight.md) for $T,H$. Thus for any
regular point $y$ of the $R'$ arrangement on $b$, and any chamber $S$
of $R$ on $a$ containing all roots of $R$ positive at $y$,

$$
 T(\operatorname{pos}_{R'} y)=\operatorname{pr}_b H(S).
$$

Moreover let $D$ be any `FaceSections`, let $Q$ be a face for $R'$ on
$b$, and write $b_Q$ for its face space. If $P$ is a chamber above $Q$
and $S$ a chamber above $\operatorname{pos}_R(D.x(Q))$, then

$$
 \operatorname{pr}_{b_Q}T(P)=\operatorname{pr}_{b_Q}H(S).
$$

This last equality allows the two chamber choices to be made independently.
No compact subgroups enter the construction of $T$.

For the reduction, choose a regular point of each chamber on $b$ and a
chamber above it on $a$. Compare two choices by a
[path of adjacent chambers](RaoChambers.md) on $a$. Orient each nonzero
restricted root using the appropriate sign in $R'$. The projected jumps
of $-H$ then vanish for two lifts of the same chamber. For adjacent
chambers they are nonnegative multiples of the wall vector. Summing
along the path gives independence and positivity. For the face formula,
all the $R$-roots positive at $D.x(Q)$ remain positive at a regular
point of $P$. The [common face projection](FaceExpansion.md) on the
centralizer side therefore applies to both lifts. The center inclusion
in `FaceSections` permits further projection to $b_Q$.
