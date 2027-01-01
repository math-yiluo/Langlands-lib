# Propagation of irreducible classes

For a [system](../LocalCenter/System.lean#L11) at depth $b$ with invertible
level pro-orders, `PurePropagation` quantifies over each positive-grade
cell, each point $x$ there and each selected simple object at $x$. The
choice of offered plane can depend on that class. A single simple Levi
object must induce the given class at $x$ and selected classes at **all**
points of the plane, as in [`HasFamily`](Labels.md). This is the
classwise version of [`FlatCover.Propagates`](../FlatCover.lean#L42),
extended to all positive grades. It makes no test on the support of any
evaluated module.

* `initial_propagation` treats a system selecting precisely the simple
  objects with trivial action. Choose any offered plane and use
  `constant_family` from [Labels](Labels.md).
* `PurePropagation.on_plane` applies when a given simple label on an
  offered plane induces a selected class at $x$. Match this with a label
  from propagation, then apply [exchange of classes](Exchange.md) and
  equivariance to obtain selection everywhere on the given plane. By
  `pure_iff_label` the existence of an inducing label for a simple class
  is equivalent to nonvanishing parahoric restriction.
* `subdivide` retains the same selections on a refined grid. Containment
  of cells implies containment of their closures, giving the new face
  inequality. With more cuts and [PlaneFacts](Planes.md), every positive
  refined cell comes from a positive old cell and has a subflat of the
  chosen plane at its point. `PurePropagation.subdivide` applies
  `family_subflat` and isomorphism invariance to that subflat.
