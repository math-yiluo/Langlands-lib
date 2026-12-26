# A first-order congruence and the Haar ratio for compact subgroups

`twistedLattice` proves `TwistedLatticeStatement`. Write $D(x,y)=(2x,y)$,
$s(x,y)=(-x,y)$, $A=t_nL$ and $B=t_nD(L)=D(A)$. Both lattices are
compact open since $D$ is a linear automorphism. The splitting of $A$
gives $B\subseteq A$, $s(A)\subseteq A$ and $p-s(p)\in B$ for $p\in A$.
If $s(p)=p$ then the first coordinate of $p$ vanishes in characteristic
zero, so $p=D(p)$ lies in $B$ whenever $p\in A$.

For large $n$, all of $A$ lies in the chart source where the twist is
represented by $s$. For $p,q\in A$ the product $e(p)e(q)$ belongs to the
chart target and

$$e^{-1}(e(p)e(q))-p-q\in B.$$

Indeed, after division by $t_n$ the error tends uniformly to zero. To see
this, enclose $L\times L$ in a closed ball of radius $R>0$ and take a
closed ball of radius $r>0$ around zero inside $D(L)$. The derivative
hypothesis bounds the error near zero by $r/R$ times the norm of the pair.
The rescaled pairs eventually all lie in this neighborhood.

Consequently $J=e(A)$ and $K=e(B)$ contain the identity and are closed
under multiplication. They are compact open by the chart properties.
For either of these sets $H$ and any $x\in H$, the compact semigroup
$xH$ contains an idempotent. This can only be the identity in a group,
so $x^{-1}\in H$. The displayed congruence makes the coordinate reduction
$J\to A/B$ additive on products, with kernel $K$. This proves conjugation
stability. Since $s$ acts trivially on the quotient, $g\theta(g)^{-1}$
lies in $K$ for $g\in J$. Injectivity of the chart identifies fixed elements
with fixed coordinates, giving the asserted inclusion of fixed elements.

Two steps are public lemmas, stated for any normed space $E$ over a
nontrivially normed field $F$ and any chart $e$ of a topological group.
`TwistedLattice.shrink` says that if $L\subseteq E$ is compact and the
scalars $t_n$ tend to zero, then eventually $t_nL\subseteq U$ for every
neighborhood $U$ of zero. `TwistedLattice.error` is the congruence above
for a chart satisfying `ChartAddition`, a compact additive subgroup $L$
and an open additive subgroup $B$: eventually, for all $x,y\in t_nL$,
the product $e(x)e(y)$ lies in the chart target and
$e^{-1}(e(x)e(y))-(x+y)\in t_nB$. The remaining steps are private lemmas
of the file.

Finally `chartVolume` identifies a group Haar measure with additive Haar
volume on small compact sets in the chart. The scalar comparing that group
measure with the prescribed one occurs on both sides. Apply
`map_linearEquiv_addHaar` to $D^{-1}$ to compare $D(A)$ with $A$. The
block determinant of $D$ is $2^{\dim_F M}$, giving the claimed factor.
