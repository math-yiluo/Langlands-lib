# Shrinking invariant exponential charts

`Langlands.Endoscopy.Transfer.Exponential.smallInvariantChart` proves `SmallInvariantChartStatement`. The construction refines a given ordinary chart using continuous invariants of the rational adjoint action.

## An invariant neighborhood in the saturation

Fix a nonzero scalar $a$ with $a^n\to 0$. For a compact set $K$ containing no null direction, `Shrinking.avoid` constructs a clopen invariant neighborhood $D$ of zero disjoint from $K$ with $aD\subseteq D$. At each $x\in K$ choose a continuous scalar invariant $p$ with $p(x)\ne p(0)$ and a clopen neighborhood $B$ of $p(0)$ missing $p(x)$. Impose

$$p(cy)\in B\qquad(c\in\{0\}\cup\{a^n:n\ge 0\}).$$

This condition is closed by intersection and open by the tube lemma, since the scalars form a compact set. It is invariant and preserved by multiplication by $a$. The condition with $c=1$ excludes $x$. Compact induction combines such conditions by finite intersection.

In `Shrinking.shrink`, take a compact open neighborhood $C$ of zero inside the prescribed Lie neighborhood, and let $S$ be its open adjoint saturation. Apply the construction to

$$K=\{y\in C:a^{-1}y\notin S\}.$$

This compact set contains no null direction. Indeed, `nullTriple` and `sl2Dilation` let us conjugate any nonzero null direction $y$ to $a^{2n}y$ for each $n$. The same conjugations bring $a^{-1}y$ arbitrarily close to zero. The zero vector is also excluded from $K$.

For $x\in D$ with $ax\in S$, some conjugate $y$ of $ax$ belongs to $C$. Then $y\in D$, so $y\notin K$ and $a^{-1}y\in S$. Thus $x\in S$. Since $a^nx$ eventually belongs to $C$, induction gives $D\subseteq S$.

## Restriction and unipotent logarithms

`Shrinking.restrict_chart` takes the preimage of the requested identity neighborhood under the original chart and applies `shrink`. By invariance the resulting $D$ lies in the original domain. The restricted map is both an open and a closed embedding, hence a homeomorphism onto its clopen image. Equivariance gives the required conjugacy into the identity neighborhood.

Given an ambiently unipotent point, `raoLogarithm` gives a Lie logarithm $x$ in the subgroup with nilpotent representation differentials. By `raoLieStructure`, $x$ is zero or a raising element of a rational triple. In both cases `Shrinking.contract` produces conjugates tending to zero. Thus $x$ lies in every invariant chart domain and every continuous scalar invariant agrees at $x$ and zero. `NullDirection.derived` gives membership in the first derived algebra. Uniqueness of the Lie exponential identifies the chart image with the given point.
