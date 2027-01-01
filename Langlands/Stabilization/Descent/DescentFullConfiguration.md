# Full activity of a geometric row

For the common torus of a row `W : DescentGeometry.Row P p T`,
`FullConfiguration W` requires two facts for every absolute root $a$.
Its restriction has neither a half nor a double among the restricted
roots, meaning it has type 1. Also $a$ is an integral twist iterate of
some $W.\mathrm{ambient}(j)$, where $j$ ranges over **all signed roots**
of the second pinned group. This lift corresponds to the first root
$\tau j$.

The predicate isolates the fullness used for equality in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 378–379 and III.6.2, p. 382. In the notation of the geometric
row, `Row.Realized.left_iff` turns the orbit condition into membership
of every absolute root in the lifts of $R(s,t)$. The predicate concerns
the whole ambient system across cycles. It makes no separate assertion
about the torus parameters or the classification of the folding.
