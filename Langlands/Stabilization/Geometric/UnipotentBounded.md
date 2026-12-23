# Compact containment at finite places

`Langlands.Stabilization.Geometric.UnipotentBoundedStatement` has two
conclusions over a number field $F$.

* At any finite place of $F$, each unipotent point of a component belongs
  to a compact subgroup in the rational point topology. The subgroup may
  depend on the point.
* Let $a$ be a `Descent.RationalOrbit` at $S$, with rational representative
  $x$ and semisimple part $s$. For every $V$ containing the infinite places,
  $s^{-1}x$ satisfies `GlobalKGroup.BoundedOutside` at $V$. This means
  membership in some compact subgroup at each place outside $V$. There is
  no inclusion condition between $V$ and $S$.

This is a derived lemma for the bounded classes in Arthur, *A stable
trace formula I. General expansions*, §2, pp. 30–33
(`arthur-stable-trace-formula-I`). To restrict unipotent orbital data
from $S$ to $V\subseteq S$, one needs boundedness also at the removed
places. A unipotent matrix has powers given by finite binomial expansions
with integral coefficients, so its powers and their inverses stay in a
compact set over a finite completion. A closed matrix representation
transfers this argument to the component. Outside $S$ the defining
boundedness of both $s$ and $x$ and their commutation already control
powers of $s^{-1}x$. The assertion concerns compact containment and does
not prescribe a particular hyperspecial subgroup.
