# Orders adapted to a weighted skew lattice

The condition on the line displacement in `frameLineLevel` uses left
multiplication by a coefficient $a$. To relate it to ordinary order levels,
`weightedFrameLattice` takes the inverse image $W$ of $M\Lambda$ under this
multiplication. The following construction controls the skew part separately
from the integral scalar direction of the similitude Lie algebra.

Suppose $W$ is an additive subgroup stable under an involution $\tau$ and
$WW\subseteq 2W$. These are the conditions in `IsEvenFrameLattice`. Define

$$H=\{x\in W\mid x-\tau(x)\in 2W\}.$$

This is `frameSplitLattice`. It contains $2W$, so it contains every product of
two elements of $W$. Thus $\Gamma=\mathbb Z 1+H$ is a subring, defined by
`IsEvenFrameLattice.order`. Applying $\tau$ preserves this subring. Every
$x\in\Gamma$ still satisfies $x-\tau(x)\in 2W$ because the involution fixes
the integral scalars.

Let $a$ be a symmetric unit for $\sigma$ with adjoint $\tau$ in the sense of
`IsFrameAdjoint`. If $\Lambda$ is stable under $\sigma$ and
$d a^{-1}\in\Lambda$, the choice $M=2d$ gives the two conditions above.
Indeed $a\tau(x)=\sigma(ax)$, and for $x,y\in W$ one can write $y=2u$
with $u\in\Lambda$, so $xy=2xu\in 2W$.

Over the rationals, `stable_frameSplitOrder` shows that the resulting order is
full when $M$ is positive and the original order is full. More generally the
proof needs $Ma^{-1}\in\Lambda$ and the two conditions on $W$. Then
$\Gamma\subseteq\Lambda$ gives finite generation. If $na\in\Lambda$ for a
positive integer $n$, then $2Mn\Lambda\subseteq 2W\subseteq\Gamma$, which
gives the rational span.
