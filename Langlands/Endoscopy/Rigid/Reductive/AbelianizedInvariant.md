# The bijective invariant on abelianized rigid cohomology

In the setting of `PullInvariant`, `abInvariant` descends the invariant to
Kaletha's abelianization. With the local invariant hypothesis, this map to
$\bar Y_{+,\mathrm{tor}}$ is bijective. Its direction is the inverse of the
one used for the isomorphism in Theorem 4.11.

For the pullback $P$ of a z-extension of $\bar G$, base change identifies
the kernel of the projection $P\to G$ with the central torus of the
extension and gives scheme surjectivity. The projection is also surjective
on geometric points. Apply `Reductive.exists_coverProjection` using the
simply connected derived group supplied by the cocenter model. The two
consequences of this comparison are as follows.

* A witness of `AbRelation` lifts to a modification of a lift of the first
  class, preserving its cocenter image by `IsCoverProjection.lift_relation`.
  Compute both invariants in this one pullback. They agree, so `Quot.lift`
  defines `abInvariant`.
* On one pullback, equal cocenter invariants imply equality of cocenter
  images. By `IsCoverProjection.ab_eq` the projected classes then agree in
  abelianized cohomology. This is `pull_ab_eq`.

For surjectivity, `exists_pullMap` lifts a lattice class to a suitable
pullback. The surjectivity of its cocenter invariant realizes that lift by
a rigid class. Project this class and use `rigidInvariant_pull`.

For injectivity, lift two representatives with equal invariant to two
pullbacks. Apply `exists_pull_refinement` to the identity morphism. This
produces a common refinement with a lattice class projecting to the common
invariant. Realize the class on that refinement by cocenter surjectivity.
For each of the two projections, `ab_eq_along` compares the projected
realization with the original lift. Their cocenter invariants agree since
`pullValue_map` gives equality after lattice projection and
`pullMap_injective` detects equality there. The fixed-pullback comparison
then gives equality in abelianized cohomology downstairs. Both original
classes are consequently equal to the projection of the common realization.
