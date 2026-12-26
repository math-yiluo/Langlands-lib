# Character cancellation in the enlarged subgroup

`chartCommutator` proves `ChartCommutatorStatement`. This is a chart and
norm argument for the commutator step in the compact character calculation
motivated by Varma, *On descent and the generic packet conjecture*,
Lemma 5.28(a), p. 142. It uses a quadratic conductor as in the statement.

Let $D(x,y)=(2x,y)$. Enlarge $L$ to $L_2=\frac12 L$ in both coordinates.
This is a split compact open additive subgroup. We have
$D(L)\subset L\subset L_2$ by splitting and additivity. By
`twistedLattice`, $W=e(t_n L_2)$ is eventually a subgroup. The congruence
`TwistedLattice.error` with target $D(L)$ ensures that the inverse chart
modulo $t_nD(L)$ is additive on $W$. Its kernel is the given $K$, so all
commutators in $W$ lie in $K$.

Uniformly on $W$ one has $\|\rho(g)-1\|\le b\|t_n\|$ by compactness,
shrinking and the assumed big-O estimate. Set $X=\rho(g)-1$ and
$Y=\rho(h)-1$. Then

$$\rho([g,h])-1=(XY-YX)\rho(g^{-1})\rho(h^{-1}).$$

The inverse factors have norm at most $1+\|1\|$ for large $n$, since
inversion preserves $W$. Applying the identity twice bounds the deviation
of every double commutator by
$4b^3(1+\|1\|)^4\|t_n\|^3$. Eventually this is at most $c\|t_n\|^2$,
so the character kills these double commutators.

For $g=e(t_n(x,y))$ with $(x,y)\in L$, choose $h=e(t_n(x/2,0))$.
Both $h$ and $\theta h$ belong to $W$, even when halving fails to
preserve $L$. The inverse chart of $k=g\theta(h)h^{-1}$ is congruent to
$t_n(0,y)$, which lies in $t_nD(L)$, hence $k\in K$.
For $m\in K$ fixed by $\theta$, put $u=[h,m]$ and $v=[\theta h,m]$.
They have equal character by twist invariance. The group identity

$$[g,v]v[g,m]=kumk^{-1}m^{-1}$$

now gives $\eta([g,m])=1$, since $[g,v]$ is a double commutator. All
bounds precede the choice of $K$ and its character.
