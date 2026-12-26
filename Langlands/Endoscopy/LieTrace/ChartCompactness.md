# From invariant clopen cutoffs to compactness modulo rational conjugacy

`Langlands.Endoscopy.LieTrace.ChartCompactnessReductionStatement` is an
internal implication between three statements of
[`OrdinaryBounds`](OrdinaryBounds.md). It removes one independent input
from the support argument in `OrdinaryBoundsReductionStatement`.

Assume `ChartCutoffStatement` and `TorusChartsStatement`. The first gives
clopen invariant sets $U_c$ on the rational Lie algebra, saturated under
stable conjugacy, recognizing integrality of the scaled character values
on each torus chart. The second gives a rational maximal torus chart for
every geometrically toral rational element over any field of characteristic
zero. Then `ChartCompactnessStatement` holds. More precisely, let $F$ be
a nonarchimedean local field of characteristic zero with algebraic closure
$K$, let $G$ be connected reductive over $F$, and fix $c\in F^\times$.
There exists a compact subset of $\mathfrak g(F)$ meeting the rational
orbit of every rational element stably conjugate to an element with
a $c$-integral torus chart.

## Origin of the implication

Stable conjugacy preserves geometric torality and membership in $U_c$.
Thus every element in the conclusion has a rational torus chart and
belongs to $U_c$. The finiteness theorem
`Langlands.GroupScheme.maximalTorusRationalConjugacyFiniteness` reduces
the bound to finitely many maximal $F$-tori, one from each rational
conjugacy class.

For a fixed torus, choose linear coordinates on its Lie algebra. On the
compact set of vectors with integral coordinates and at least one
coordinate equal to $1$, every vector is detected by some differential
character after scalar extension. Scaling a nonzero character value by
some $d\in F^\times$ makes it nonintegral. The complements of the pullbacks
of $U_d$ therefore cover this set. They are open, so finitely many $d$
suffice. For a nonzero vector in the pullback of $U_c$, divide by a
coordinate $a$ of largest absolute value. If the normalized vector misses
$U_d$, then $d/(ac)$ cannot be integral, so $ac/d$ is integral. This
bounds the original vector by a finite union of scaled compact boxes.
The zero vector causes no restriction. This argument uses no topology
on the algebraic closure.
