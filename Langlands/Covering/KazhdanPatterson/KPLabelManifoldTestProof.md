# Trace class and support of a labelled test

`kpLabelManifoldTest` proves `KPLabelManifoldTestStatement`. The finite
coordinate inclusions commute at distinct places and each commutes with
the outside level. The purely archimedean subgroup commutes with the image
of the finite map. Apply `kpJointLevelEvaluation` to the label space with
its isometric inclusion into the quotient $L^2$ space, whose adjoint is the
orthogonal projection. Trace class passes to the extension by zero.

`kpLabelExtension_range` gives the discrete and genuine conditions. Every
selected summand lies in the prescribed central eigenspace, which is closed,
so the label space also lies in it. The positive square of the integrated
manifold test preserves outside invariants by commutation, and the finite
tests preserve them by `kpFiniteTests_fixed`. Apply `outside_mem` and
`traceFiniteMap_inclusion` to recover invariance under each individual tame
lift. Finally, for a retained subspace both trace weights use the same
compression if it is closed and vanish otherwise.
