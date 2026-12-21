# Compact character commutators in a split chart

`ChartCommutatorStatement` addresses the commutators used in
`FactoredPushStatement`. Its fixed-element conclusion models the step
just before (5.13) of Varma, *On descent and the generic packet conjecture*,
Lemma 5.28(a), p. 142. The quadratic conductor is motivated by (5.11),
p. 141. The double commutator condition is used in the group-theoretic
polarization of the twisted defect.

Use the field, spaces, group with Borel Haar measure, chart, twist, split
compact open additive subgroup $L\subset M\times T$ and scalars $t_n$
of `TwistedLatticeStatement`. Thus the group law is strictly tangent to
addition, the twist acts near zero by $(x,y)\mapsto(-x,y)$, and $t_n$ tends
to zero. Suppose a monoid homomorphism $\rho$ from the group to a normed
ring satisfies $\rho(e(v))-1=O(\|v\|)$ at zero. Fix $c>0$.

Write $D(x,y)=(2x,y)$ and $J=e(t_n L)$. For all sufficiently large $n$,
let $K$ be any subgroup with underlying set $e(t_nD(L))$. Let
$\eta:K\to\mathbb C^\times$ be a character with equal values on elements
of $K$ related by the twist and with

$$\|\rho(k)-1\|\le c\|t_n\|^2\quad\Longrightarrow\quad \eta(k)=1.$$

For $g,h\in J$ and $m,k\in K$ with $m$ fixed by the twist, both $[g,m]$
and $[g,[h,k]]$ have character one whenever they belong to $K$. The bound
on $n$ is independent of $K$ and $\eta$. The conductor bound and the
invariance condition are hypotheses on the character.
