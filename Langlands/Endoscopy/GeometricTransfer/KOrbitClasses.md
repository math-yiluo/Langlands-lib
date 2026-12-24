# Rational classes across a real K-space

The real inversion formulas of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, p. 92, use a disjoint union of rational transversals over the components. This module derives a classification for a geometric orbit from the K-space frame of I.1.11. It gives the indexing for representatives of such an orbit independently of any endoscopic datum.

Fix a point $p$ in component $i$ with geometric coordinate $x$. `orbitEquiv` identifies the set of rational conjugacy classes in the geometric orbit of $p$ with the classes of `CentralCocycle` under coboundaries in the full twisted centralizer of $x$. These are exactly the centralizer cocycles whose ambient class is in the simply connected image, taken modulo centralizer cohomology. The result applies to a geometric orbit even when no comparison with stable conjugacy has been made.

## Comparing representatives

`Rational` means conjugacy by a rational element in the same component. `rational_iff` identifies this with the relation on the corresponding `rationalTwist` chart. In the latter convention conjugation uses the inverse group element on the left.

Suppose that a geometric conjugator $g$ gives a point $q$ in component $j$ and represents $z_\sigma=g^{-1}u_{ij}(\sigma)\sigma(g)$. Replacing $g$ by $gs$ for an element $s$ of the centralizer does not change the point and replaces $z_\sigma$ by $s^{-1}z_\sigma\sigma(s)$. Conversely two conjugators giving the same point differ by such an $s$. Multiplication on the left by the frame image of a rational element in component $j$ changes $q$ by rational conjugacy and leaves the cocycle unchanged.

Suppose now that $g$ and $b$ give the same cocycle at points in components $j$ and $k$. Then $bg^{-1}$ gives a cohomology between the projected frame cocycles. By `unique_component` we have $j=k$. The same equation now says that $bg^{-1}$ satisfies group descent for this component. `descend_group` gives the rational element conjugating the two points. After allowing for the change by $s$, `Represents.eq_iff` identifies equality of cocycle classes with rational conjugacy.

## The bijections

`label` takes the class of any representing cocycle provided by `KCocycle`. Uniqueness makes this independent of the choice. Realization of every cocycle gives surjectivity. The preceding comparison identifies the fibers exactly, proving `orbitEquiv` on the quotient. `transversalEquiv` gives the corresponding bijection on any index set whose points cover the geometric orbit up to rational conjugacy with no two distinct indices rationally conjugate.
