# The largest pro-$p$ subgroup of a local torus

`torusPositive_properties` proves [TorusPositiveStatement](TorusPositive.md).
Let $p$ be the residue characteristic and let $P$ consist of the points
$x\in T(F)$ for which $x^{p^n}\to 1$.

In any pro-$p$ subgroup, every identity neighbourhood contains an open
normal subgroup $N$. For each element $x$, its image in the quotient
by $N$ has $p$-power order. Hence $x^{p^m}\in N$ for some $m$, and
$x^{p^n}\in N$ for every $n\ge m$. This proves convergence in the
subgroup and thus in $T(F)$, so $P$ contains every pro-$p$ subgroup.
Conversely, if the powers converge for all elements of a compact
subgroup of $T(F)$, take any open normal subgroup and lift each element
of the quotient. Some $p$-power of the lift belongs to the open subgroup,
so the quotient is a $p$-group. Total disconnectedness is inherited from
$T(F)$, giving the pro-$p$ property.

Use `torusIntegralModel` to choose an integral model. Its level-one
congruence subgroup is open and pro-$p$, hence contained in $P$. Thus $P$
is open and also closed. The common norm kernel $K$ is open by
`isOpen_rationalCommonNormKernel`. For $x\in P$ some $x^{p^m}$ belongs
to $K$. Each rational character valuation of $x$ is then an integer
annihilated by $p^m$, so it vanishes. This proves $P\subseteq K$.
By `torusNormKernelCompactness`, $K$ is compact. Its closed subset $P$
is compact, so the converse above applies.

Finally let $V\subseteq K$ be an open pro-$p$ subgroup of index $a$
prime to $p$. We already have $V\subseteq P$. By `proPPower`, every
element of $P$ is an $a$-th power of an element of $P\subseteq K$.
Such powers lie in $V$ since the abelian quotient $K/V$ has order $a$.
This gives $P\subseteq V$ and proves equality.
