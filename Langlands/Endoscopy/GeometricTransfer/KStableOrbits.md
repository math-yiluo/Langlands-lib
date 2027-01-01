# Geometric distributions on real K-spaces and stable support

Mœglin–Waldspurger, vol. 1, I.5.2, pp. 120–122 and I.5.7, p. 134, use
geometric distributions with support over semisimple classes, taking the
parts of a stable class in all components of a real K-space. Here the class
is `KOrbital.stableSemisimpleClass`, using `MW.KSpace.Stable` as in I.4.7,
pp. 85–86. The following consequences use the support definition of the
local quotient from `ArchLocalization`.

`stablePartRepresentatives` constructs the finite rational orbit data in
each component from the source data. If the component misses the class, take
the empty semisimple set of representatives. Otherwise, change to a
representative in the component using `part_stableSemisimpleClass` and use
`stableChartRepresentatives`. `stableUnionRepresentatives` combines the
semisimple representatives for finitely many classes and supplies the
unipotent representatives by `OrbitRepresentatives.ofSemisimple`.

It follows from `geomOver_eq` that every continuous functional on the
invariant quotient supported over one such class or a finite union is
geometric (`atStableClass_eq` and `geomOver_stableUnion`). For a single class,
`stableLocalDual` identifies these distributions with the continuous dual of
the quotient by the closure of the image of tests supported away from the
locus. This uses `supportedEquiv`. The forward map evaluates by first
localizing the test, as shown by `stableLocalDual_apply`.

For the converse support statement, `jordan` takes the rational semisimple
part in the point's own component. `locus_eq_preimage` expresses support
loci as inverse images under this map. Given a finite rational orbit cover,
apply `jordan` to the representatives. Equivariance under rational twisted
conjugation and `stable_conj` put every point of each orbit over the stable
class of its representative's semisimple part. Thus `mem_geometric_stable_iff`
characterizes geometric distributions by support over some finite union of
stable semisimple classes. This criterion does not assert a direct sum
decomposition.
