# Reading signed orbital weights from Whittaker factors

`SignedFactorWeightsStatement` compares the local scalar equation of
[SignedClassWeights](SignedClassWeights.md) with the absolute transfer
factor of [WhittakerProductStatement](../Tempered/WhittakerProductStatement.md).
It isolates the normalization issue in Varma, *On descent and the generic
packet conjecture*, Notation 2.1(c), p. 115 and Lemma 6.7, p. 146. The
latter compares the centralizer measures and orbital integral factors for
two transfer conventions.

Use the signed twist and Lie coordinates of
[SignedTorusDiscriminant](SignedTorusDiscriminant.md), including the
opposite shift and moving torus modulus $\tau$. There is one open
neighborhood of zero in the skew space and an open neighborhood for each
root and pairing chart, at zero and the marked point respectively. Take
$t\ne0$ and $x$ with $t^2x$ in the skew neighborhood and $i(x)$ of
separable characteristic polynomial. Suppose $y$ is twisted conjugate
to the fixed exponential of $i(t^2x)$, and set $\Delta$ equal to its
twisted square-root discriminant. Then $\Delta\ne0$ and $\tau>0$.

For a family of absolute pieces $P$ at this pair, require
`FullTorusMatrix` for the source Lie quotient and the tangent action
at $y$. Require the root coordinates $M$ at scale $t$ and pairing
charts $I,J$ to display the root terms, splitting and invariant on
the given neighborhoods as in [BifactorDescent](BifactorDescent.md).
The leading arguments of $M$ are regular. Put

$$
 L=P_M I_* J_*,\qquad c=\epsilon(D.\mathrm{character}),\qquad
 R=P.\mathrm{absolute}(\epsilon,D)\,P.\mathrm{targetLie}.\mathrm{root},
$$

where $P_M$ is the product at the leading arguments and the starred
values are inverse pairings at the marked points. For any $a,w\in\mathbf C$
and $m\in\mathbf R$ the criterion is

$$aR=w\Delta c\sqrt{\tau}\,m\quad\Longleftrightarrow\quad aL=w\tau m.$$

In particular, both $(a,m)=(1,\tau^{-1})$ and $(\tau,1)$ give the unique
weight $w=L$. The norm of $L$ is one if the root chart fields are proper
and both pairing charts are liftable.

The parameter $m$ allows for the ratio between a chosen centralizer
measure and the Lie measure. The two specializations identify what the
weight must be **if** the transfer scalar and measure have the indicated
normalizations. The calculation does not construct the charts, identify
any given measure, or imply that the supplied local constant has norm one.
