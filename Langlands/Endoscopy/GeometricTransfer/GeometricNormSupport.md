# Semisimple supports above a geometric norm class

The opening of Mœglin–Waldspurger, *Stabilisation de la formule des traces
 tordue*, vol. 1, I.5.7, p. 134, associates a possibly empty finite union of
semisimple stable classes to a prescribed class. This module treats the
underlying geometric conjugacy problem on one component. Over the reals the
finer stable conjugacy relation requires a further step.

Fix a point $p$ of the source over an algebraic closure. `source` consists of
rational twisted semisimple points geometrically conjugate to $p$. For
`NormData` with chart $N$, `target` consists of rational twisted semisimple
points which, over the algebraic closure, are related to $p$ by $N$.
`related_iff` uses uniqueness of the geometric norm class to show that
membership agrees for related semisimple points in characteristic zero.

For a connected reductive source and a twist of finite geometric outer order,
`mem_source` identifies this condition on semisimple points with equality to
the finite tuple of twisted traces at $p$, provided the orbit of $p$ is closed.
`source_fiber` passes to arbitrary points by constancy on Jordan fibers. This
argument needs no rational representative of the class of $p$.

Under finite geometric outer order on the source, `finite_image` bounds the
image of the target under any geometric class function by the image of the
finite set of torus parameters from `normParametersFinite`. In particular the
target has finitely many twisted trace values. For a connected reductive
target with twist of finite geometric outer order, `finite_classes` chooses
one rational representative per value and uses separation of closed orbits
and invariance of the norm relation to recover exactly the target.
