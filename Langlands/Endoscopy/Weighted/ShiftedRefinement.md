# Refinement of a shifted diagram class

This construction relates the shift of the Lie parameter in Waldspurger §§5.1–5.4 to the `SCRefinement` used in passing from (5) to (6) on pp. 154–155.

A `ShiftedClass` records a regular diagram, a rational barred point, a rational point $X$ of the corresponding inner class in the covering Levi, and the central Lie elements transported by the diagram. `class_eq` uses `diagramInnerClass` to identify the inner class with the rational locus of the geometric orbit of $X$. `shift_bij` applies `diagramLeviShift` to the differential plus the given central element. In particular the translated $X$ supplies a base point for `lieClassPoint` in the ordinary Levi.

`exists_projection` uses `diagramOrbitRefinement` at this base point to obtain the action, projection, finite index and rational representatives. Given an injective homomorphism of the rational Levi into the ambient group, `Projection.refinement` constructs the corresponding `SCRefinement` on these Lie algebras. The inverse on the shifted locus follows from surjectivity there and the left inverse on the covering Lie algebra.

`Presentation` allows the same calculation in other coordinates. A map on the ordinary Lie algebra must take the shifted locus into the chosen class, and projection followed by reading the covering vector must undo the shift. The identity coordinates of `Projection.presentation` meet these conditions. `Presentation.lift` proves that every rational vector in the pinned stable orbit lifts. `Projection.shift_point` shows that shifting the refined point gives the action of the inverse of its very own `scOrbitTransporter` on the ordinary representative.
