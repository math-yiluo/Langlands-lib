# Unitary points of congruence levels for the split order

Let $a$ be an invertible symmetric element for the rational involution $\sigma$,
with adjoint $\tau$ given by $\sigma(x)a=a\tau(x)$. The map
`IsFrameAdjoint.finiteInclusion` identifies finite adelic isometries of the
line of coefficient $a$ with unitary points for $\tau$ and includes them in
the similitude group with multiplier one.

Let $\Lambda$ be a full $\sigma$-stable order, $M>0$, $Ma^{-1}\in\Lambda$,
$da\in\Lambda$, and suppose $W=Ma^{-1}\Lambda$ is a $\tau$-stable lattice
with $WW\subseteq 2W$. Let $\Gamma$ be its order from `HermitianSplitOrder`.
For every positive $N$ divisible by $2Md$, `preimage_congruencePoints`
identifies the preimage of the level $N$ congruence subgroup for $\Gamma$
with the level $NM$ line test $a(g-1)\in NM\widehat\Lambda$.

This follows from the tests of `HermitianSplitCompletion`. The inverse
condition in the congruence subgroup is automatic by $g^{-1}=\tau(g)$.
Writing $g-1=Nz$, the unitary equation yields
$$z+\tau(z)=-Nz\tau(z).$$
For $z$ in either $\widehat\Gamma$ or $V_M=Ma^{-1}\widehat\Lambda$, both
$z$ and $\tau(z)$ belong to $\widehat\Lambda$, by stability and the
assumption on $Ma^{-1}$. Thus the right side belongs to $2V_M$ by the
assumptions on $N$ and $da$. If $z\in\widehat\Gamma$, adding the skew
difference gives $2z\in 2V_M$, hence $z\in V_M$. Conversely, if $z\in V_M$,
subtracting the symmetric sum from $2z$ gives the required skew test for
$z\in\widehat\Gamma$. Multiplication by $N$ gives the claimed level.
