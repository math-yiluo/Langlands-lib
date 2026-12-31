# The fixed apartment of a rationally corrected twist

`RationalFixedApartmentStatement` is an internal step in rational twisted descent. Fix a torus embedding, a `RationalApartmentMetric` on its real cocharacter space, and a `BasedApartmentAction` for the same twist. The latter supplies a rational inner correction stabilizing the torus and a fixed generic cocharacter.

There is a Euclidean space of some finite dimension and a linear injection `f` onto the fixed subspace for the resulting torus action. Its inner product is the one induced by the given ambient metric. Each integral character gives a vector by evaluation along `f` and inner product duality. The vectors obtained from all relative roots form a finite `GMFamily.IsRootSet`, with repetitions discarded.

Keeping the ambient metric in the statement allows later comparisons of orthogonal projections for different Levi subgroups inside one apartment.
