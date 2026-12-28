# Scaling in fixed chambers

`NonstandardRescalingStatement` treats the change of root data, stable
classes and places at the start of Mœglin–Waldspurger, vol. 2, VI.5.7,
p. 700, with the induction bound of VI.5.8, pp. 703–704. It concerns
positive rational scalars. Keeping the two chambers and the root
bijection fixed requires positivity because `Triple.roots` imposes
positive factors. The lemma on p. 700 allows a nonzero rational scalar.

Over fields \(F\subseteq K\) of characteristic zero, let \(T\) be a
nonstandard triple for two pinned groups. For each \(q\in\mathbf Q_{>0}\)
there is a triple \(T'\) for the same groups with the same root bijection,
the factors multiplied by \(q\), and both rational maps multiplied by
\(q\). This is the predicate `Scaled`. For every such triple, the map on
the Lie algebras of the tori is multiplied by \(q\). A pair \((Y,Z)\)
of rational Lie elements corresponds for \(T'\) exactly when there is
some \(W\) corresponding to \(Y\) for \(T\) with \(Z=qW\). The relation
`LeviTriple.Corresponds` uses a common regular toral parameter.

Over a number field the following additional properties hold.

* `inductionBound` is unchanged. This refers to the component formula of
  `NonstandardBound`, including the degrees of the component orbits.
* For any finite set \(V\) outside which \(q\) is a unit at every finite
  place, `GoodPlaces` for \(V\) is equivalent for the two triples.
* Given a specialization at a place and a local rescaling by the same
  scalar, the new global triple specializes to the new local one, with the
  same field embedding and the same two torus extensions.

These assertions concern the triples and their regular classes. The
normalization of orbital integrals and invariance of the unipotent
coefficients under dilation in VI.5.7 are separate assertions.
