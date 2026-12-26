# Integral geometric diagonalization

Let $C$ be a local Levi with integral pinning data, $M$ its Levi group
and $G$ the ambient group. For $x$ in the rational Lie algebra of $M$
and a regular toral parameter $Z$, suppose that

* the image of $x$ belongs to the model Lie lattice of $G$,
* the Lie discriminant of $x$ in $M$ has order zero, and
* some geometric Levi point diagonalizes $x$ at $Z$.

Then `LocalLevi.Diagonalizes.integral` gives a geometric Levi point
realizing `IntegralDiagonalizes`. It diagonalizes $x$ at the same $Z$
and its ambient image preserves the geometric Lie lattice of $G$.

By `GeometricLie.exists_splitting_point`, a finite extension realizes
the given diagonalizer and splits the pinned Levi torus. Regularity
identifies this torus over the extension with the full centralizer of
the diagonalized vector by `Diagonalizes.centralizer`. Apply the
improvement lemma of `SplitToralTransport` to the toral model of $C$.
It gives a Levi point over the extension with integral ambient image
and the same adjoint action on $x$ as the given point.

Extend this new point to the separable closure. Compatibility of
`towerPoint` with the adjoint action preserves the diagonalization.
Its ambient image is geometrically integral by `towerPoint_map` and
`towerPoint_integral`. Finally, `integralPoint_mem_latticeFixer` follows
by transporting the model's adjoint invariance across the Lie base
change equivalence.
