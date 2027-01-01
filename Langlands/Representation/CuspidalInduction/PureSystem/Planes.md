# Incidence on a fixed flat

`Model D b` abbreviates a flat model for $z\mapsto K(z,b)$ in the
[geometry of depth grids](../Geometry.lean#L32). `Lower D F E` compares
models of the same span at depths $b,s$. It asks for equal point sets
and equal ordered radicals, and for the Levi of $F$ to be an open
subgroup of that of $E$.

`PlaneFacts D` collects the geometric inputs for transporting classes.
Fix an old cell at $y$ and a model $F$ offered there.

* The closure of the cell lies in the plane of $F$.
* Every point of this plane is incident to an old cell represented by a
  point in the plane of the same grade as $y$. That cell offers a model
  with the same radicals.
* With more cuts at the same depth, any point in the old cell closure
  has a refined cell offering a [subflat](Labels.md) of $F$.
* For $s<b$, a single lower model $E$ works for all points of that
  closure. At each such point the grid with the additional $s$-cuts
  offers a subflat of $E$.

These are geometric consequences of the frame construction underlying
[FrameCovering](../FrameCovering.lean#L29) and
[ActualPassage](../ActualPassage.lean#L28). [ActualPlanes](ActualPlanes.md)
proves them without hypotheses on a representation or its support.

Separately, `fixed_in_cell` uses `Geometry.across` at an incident point
$x$ and constancy of the old subgroup. Some $w$ in the old cell satisfies
$K(y,b)\le K(x,s)\le G_w$. The point $w$ is found by intersecting the
cell with a neighborhood of $x$.
