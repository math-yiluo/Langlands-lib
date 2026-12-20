# Compact subgroups in a split chart for an involution

`TwistedLatticeStatement` isolates the compact subgroup geometry used in
Varma, *On descent and the generic packet conjecture*, Notation 5.15 and
Lemma 5.17, p. 139. The larger subgroup corresponds to the enlarged lattice
of Notation 5.15. The chart can be any chart satisfying the two local
conditions below. The last conclusion uses the inverse of Varma's first
group variable.

Let $F$ be a nonarchimedean local field of characteristic zero with a proper
nontrivial norm. Let $M,T$ be finite dimensional normed $F$-spaces with
proper ultrametric distances. The field and spaces lie in `Type`. Let $G$
be a locally compact second countable Hausdorff topological group with
Borel Haar measure $\mu$. Take a group automorphism $\theta$ and an open
partial homeomorphism $e$ from $M\times T$ to $G$. Assume `ChartAddition`,
so $e(0)=1$ and multiplication in the chart differs from addition by a
function with strict derivative zero at the origin. Assume also that
$\theta(e(x,y))=e(-x,y)$ near zero.

Let $L$ be a compact open additive subgroup of $M\times T$ closed under
projection to the first summand, and put $D(x,y)=(2x,y)$. Take any
sequence of nonzero scalars $t_n$ tending to zero. For all sufficiently
large $n$, the sets

$$J=e(t_n L),\qquad K=e(t_n D L)$$

are compact open subgroups of $G$, with $K\subseteq J$ and

$$\mu(K)=|2|_F^{\dim_F M}\mu(J).$$

Here the absolute value is the character for scaling additive Haar measure
on $F$. Every $\theta$-fixed element of $J$ lies in $K$. For $g\in J$ and
$k\in K$ both $gkg^{-1}$ and $g\theta(g)^{-1}$ belong to $K$. Together
these inclusions control the image of the product of $J$ with its fixed
subgroup under twisted conjugation. Comparing compact characters on this
image requires separate phase information.
