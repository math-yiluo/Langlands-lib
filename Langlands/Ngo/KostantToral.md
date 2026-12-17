# Toral coordinates on Lie algebra points

For the slice argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9, this module realizes the variables of the toral polynomial algebra as actual Lie directions in the pinned group. Its construction uses `toralTangent` and the test algebra definition of `IsToralRestriction`.

`extend` maps a ground field vector into the dual number kernel over a test algebra $A$. For vectors $v_i$ and coefficients $a_i\in A$, `combine v a` is the sum of $a_i$ times these extended vectors. The module records compatibility with algebra homomorphisms, common scaling and evaluation.

A character evaluated on a torus tangent has constant term one. Multiplication in the dual numbers therefore adds its first order coefficients, and scaling the infinitesimal parameter scales that coefficient. This constructs the linear functional `charLin`. Choose torus tangent vectors dual to a lattice basis by using `toralTangent` over the ground field at the coordinate unit vectors. Linearity and naturality show that their linear combination represents evaluation at the specified coordinates over every $A$.

`toral_directions` maps these vectors into the group by the differential of the inclusion. They have principal grade zero. Given a toral restriction $r$, the value of a Lie algebra function $P$ on `combine v a` equals evaluation of `toralCoordinates k L (r P)` at $a$. This equality applies to arbitrary functions and arbitrary commutative test algebras.
