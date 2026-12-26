# Identity auxiliary extension and the point target

`Auxiliary.identity` realizes the group part of the [auxiliary data](Auxiliary.md)
when the auxiliary projection is the identity of a separated quasi-split
connected reductive group $H$ over a field $F$, with geometrically inner
twist $\theta$. This specializes the data in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.1 pp. 27–28
and I.2.4 p. 34. The construction is useful in the [inversion example](Inversion.md),
whose endoscopic target is the group with one element. The identity
extension alone gives no dual embedding for a general group.

The kernel is the split torus of rank zero included by the unit section.
`GeneralLinearParahoric.isInducedTorus_of_isSplitTorus` uses $F/F$ as
the splitting extension of any split torus. Its character lattice is free
over $\mathbf Z$, and the trivial Galois group fixes every member of a
chosen basis. This verifies the induced condition also for rank zero.
The unit is closed by separatedness,
and its image on every test scheme is the identity subgroup. This proves
centrality and identifies the kernel of the identity map. Flatness,
surjectivity and local finite presentation follow from the identity
isogeny. The two twists coincide and commute with the projection.

## The rank-zero case

`PointTarget.group F` is the trivial group scheme and `PointTarget.twist F`
is its identity automorphism. A split torus gives its own Borel pair.
Indeed the identity inclusion is closed, and any larger closed subgroup
through which the identity factors is isomorphic to the torus by
monicity. This also holds over the algebraic closure, giving quasi-splitness
and a geometric Borel pair stabilized by the adjoint action. Conjugation
by the identity verifies geometric innerness.

`PointTarget.model` represents the full fixed subgroup by the identity
inclusion, using uniqueness of the point over every test scheme. The
identity open and closed immersion identifies the torus with its neutral
component. This proves strong regularity. For `PointTarget.projection`
the projected model is the same construction, and both the centralizer
condition and the condition of fixing lifts follow from uniqueness of
rational points. The singleton `PointTarget.representatives` covers the
stable class since the identity gives geometric conjugacy and there is
only one rational point.
