# Complex trace parameters over a geometric norm class

This specialization of `GeometricNormSupport` and `ArchTracePartition` gives
the geometric class presentations used for the semisimple supports of
Mœglin–Waldspurger, vol. 1, I.5.7, p. 134. It works on one component over an
`RCLike` field. A further decomposition is needed for the finer stable
conjugacy relation over the reals.

`atGeometric` reads the finite twisted traces on the algebraic closure via a
complex embedding. It is constant on twisted conjugacy classes and on rational
points agrees with `complexValue`. For a closed geometric source orbit,
`complex_mem_source` tests membership of a semisimple point by equality of
these tuples. `source_support` then gives a continuous geometric parameter
whose specified fiber is the full support over the source class.

`sourceClasses` chooses a single representative when the class meets the
component. Equality of its traces with those of the prescribed point gives
the covering assertion using separation of semisimple classes. When the class
misses the component the representative set is empty. `targetClasses` takes
the finite presentation from `GeometricNorm.finite_classes`. Both constructions
supply `TraceClasses`, so the distribution sums of `ArchTracePartition` apply.

For the separate question of rational orbit finiteness, `finite_src` assumes
`OrbitRepresentatives` for each geometric class through a rational semisimple
point. A nonempty fiber is the full Jordan support over such a class, using
the semisimple part of any point in the fiber. The given semisimple and
unipotent representatives thus cover it by finitely many rational orbits.
