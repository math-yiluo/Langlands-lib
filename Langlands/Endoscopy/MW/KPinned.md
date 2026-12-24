# A common pinned action for a real K-space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.11 p. 16, identify the pinned objects of the components
equivariantly for Galois and transport $\theta^*$ through the identification.
`KPinnedStatement` gives the comparison on the full based root data
for the [real K-space in rational charts](KSpace.md).

Use the algebraic closure of $\mathbb R$ as geometric field. A
`ComponentPin` is Galois pinning data, including a real maximal torus
split over this closure. Any such choice is allowed on each component.
Write $E_{ij}:G_j\to G_i$ for `KSpace.comparison` after scalar extension
and $t_{ij}$ for `shiftPoint`, the coordinate of the transported origin.
The statement gives inner Galois discrepancy of $E_{ij}$ and the identity

$$
 E_{ij}\circ\theta_j
   = \operatorname{Int}(t_{ij})\circ\theta_i\circ E_{ij}.
$$

`pinnedComparison` applies [based transport](BasedTransport.md) to $E_{ij}$.
It is the same for every representative of the frame class. These maps
respect composition for any intermediate component and pinning, and the
diagonal map with identical pinnings is the identity. In particular changing
the pinning on one component gives compatible comparisons. The maps
identify simple supports and intertwine the two star actions.

For an automorphism of a split pinned group, the statement also identifies
based transport with the [projection to based automorphisms](PinnedTwist.md).
Thus the intertwining identity for the pinned twists uses exactly the
automorphisms in `Triplet`. For every natural number $n$, the $n$th
power of one pinned twist is the identity if and only if the $n$th power
of the other is. This includes the transfer of the finite-order condition
from any one component.
