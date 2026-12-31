# The intertwining criterion for full stabilizers

Full stabilizers in §12. The two transporter cosets and the actual
Hom on the intersection are computed for the chosen orbit, including
for wild extensions. Nothing about compact constituents is used.

For two members $(x,U)$ and $(y,W)$ of the chosen orbit, an intertwiner on the common subgroup exists nontrivially exactly when $q(g)x=y$. Equivalently $g$ carries $U$ to $W$. If $g$ is one such element, the full transporter is $g H_x=H_y g$, with stabilizers taken in the acting group. The identity homomorphism recovers the ordinary assertion.

## Declarations

- [`PointTransport`](PointTransport.lean#L79)
- [`NamedOrbits.section12`](PointTransport.lean#L131) — Apply the full transporter test to both parts of the simultaneous assignment in the main theorem. The test objects have arbitrary universes.

## Direct inputs in this proof

[Intersection Hom](IntersectionHom.md), [Simultaneous](Simultaneous.md)

[Lean source](PointTransport.lean) · [Compact induction theorem](../CuspidalInduction.md)
