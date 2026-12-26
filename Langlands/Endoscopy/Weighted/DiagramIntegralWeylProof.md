# Proof of the integral Weyl representatives

`Langlands.Endoscopy.Weighted.diagramIntegralWeyl` proves
[`DiagramIntegralWeylStatement`](DiagramIntegralWeyl.md), the choice of
integral representatives in Waldspurger's change of endoscopic datum
(*A propos du lemme fondamental pondéré tordu*, §5.2). It is
`diagramIntegralWeyl_of_transport` applied to `diagramIntegralTransport`, the proof in
[`DiagramIntegralTransportProof`](DiagramIntegralTransportProof.md) of
[integral transport of maximal tori](DiagramIntegralTransport.md). The rest of
the file derives the statement from `DiagramIntegralTransportStatement`.

Throughout, \(\Omega\) is the separable closure of \(F\), points are
\(\Omega\)-points, and \(F^{\rm nr}\subset\Omega\) is the inertia fixed field.
Composites are written in Lean's diagram order: `f ≫ g` is \(f\) followed by \(g\).

## The two covers

`nonempty_diagramIntegralCover` treats a connected reductive group \(G\) with a
reductive model \(\mathcal M\). The theorem `simplyConnectedDerivedCoverExistence`
([proof](../../GroupScheme/SimplyConnected/DerivedCoverProof.md)) gives a derived
subgroup \(d : D \to G\) and a simply connected cover \(\pi : C \to D\). The
transport statement at \((d,\pi,\mathcal M)\) gives a reductive model of \(C\)
with a model map over `π ≫ d`. Its integral points are the preimage of those of
\(\mathcal M\). Its unramified integral points are the preimage of those of
\(\mathcal M\), intersected with the points over \(F^{\rm nr}\). These are the
fields of `DiagramIntegralCover`. Applied to `D.M` and to the model
`Q.point.model` of the twisted centralizer, this gives the first two conjuncts.

## Points determine homomorphisms over a separably closed field

Let \(K\) be separably closed. By `baseChanged_hom_ext`, two homomorphisms between
base changes to \(K\), with smooth source and separated target, are equal once
they agree on \(K\)-points. The source is reduced, being smooth over a field
(`isReduced_of_smooth_over_field`, [file](../../AlgebraicGeometry/SmoothReducedProof.md)).
Its \(K\)-points are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`,
[file](../../AlgebraicGeometry/PointTopology/SmoothSeparablyClosedDensity.md)).
Morphisms from such a scheme into a separated one are determined by rational
points (`hom_ext_of_denseRationalPoints`,
[file](../../AlgebraicGeometry/PointTopology/RationalDensityExt.md)). The
equivalence `baseChangeCoeffEquiv` identifies the \(K\)-points of a base change
with the \(K\)-points of the original group. The hypotheses come from
`smooth_baseChanged` (base change of a torus) and `isSeparated_baseChanged`
(base change of an affine group).

Two consequences are used below.

* `conjugatesTori_of_conj_eq`. Suppose \(g\) realizes a geometric conjugation
  \(c\) from \(j : T \to M\) to \(j_0 : T' \to M\), in the sense of
  `GeometricLie.ConjugatesTori`. Suppose also \(g' x g'^{-1} = g x g^{-1}\) for
  every point \(x\) of \(j(T)\). Then \(g'\) realizes \(c\). Indeed, the
  composites of \(j\) with conjugation by \(g\) and by \(g'\) agree on points.
* `mem_range_of_commute`. Let \(r : R \to C\) be a maximal torus of a connected
  reductive group. A point \(y\) of \(C\) commuting with every point of
  \(r(R)\) is a point of \(R\). By `baseChanged_hom_ext`, conjugation by \(y\)
  fixes the base change of \(r\). So \(y\) lies in the centralizer of the
  base-changed torus. By `maximalTorusCentralizer`
  ([proof](../../GroupScheme/Absolute/MaximalTorusCentralizerProof.md)) and the
  compatibility of centralizers with base change, that centralizer is the torus.

Finally, `map_conj_range_of_conjugatesTori` says that a point realizing a
geometric conjugation of a torus to itself normalizes the group of points of
that torus.

## Representatives by transport

`exists_unit_conj` starts from a simply connected derived cover
\(d : D \to H\), \(\pi : C \to D\), a reductive model \(\mathcal M\) of \(H\), and
a maximal torus \(t : T \to H\) with an intersected model (`IsIntersectedModel`).
Let \(x\) be a point of \(H\) normalizing the points of \(t(T)\). The last
clause of the transport statement, with both tori equal to \(t\), gives an
unramified integral point \(h\) of the model of \(C\). Its image in \(H\)
conjugates every point of \(t(T)\) as \(x\) does. The transport statement's
description of the unramified integral points places \(h\) in the preimage of
those of \(\mathcal M\), and over \(F^{\rm nr}\).

* **Twisted centralizer** (`exists_centralizer_representative`). The move
  supplies a point \(x\) of the twisted centralizer realizing the action on
  \(W\). Apply `exists_unit_conj` to the cover `N.cover`, the model
  `Q.point.model` and the torus `Q.torus` with its model. The field
  `N.unramified` turns the result into membership in `unramifiedUnit N.model`.
  `conjugatesTori_of_conj_eq` moves the action from \(x\) to the image of the
  representative \(a\).
* **Endoscopic group** (`exists_endoscopic_representative`). The same argument
  uses the cover `D.coverH` of `D.H`, the torus `D.maxU` with its model
  `D.modelU`, and `Q.pair.unramifiedH`. It gives \(m\) in
  `unramifiedUnit Q.pair.MH`.
* **Fixed group** (`exists_fixed_representative`). Here the conjugating point
  \(x\) lies in the simply connected group `D.C` itself and normalizes the
  points of the torus \(R\). Since `D.C` is simply connected, its identity is a
  simply connected derived cover of `D.C`
  (`IsSimplyConnected.isSimplyConnectedDerivedCover_id`,
  [file](../../Covering/BrylinskiDeligne/SplitK2CoverRankOne.md)).
  `exists_unit_conj` for this cover, the model `D.L` and the torus `D.maxR`
  gives \(n\) in `unramifiedUnit D.L` that acts on the points of \(R\) as \(x\)
  does. Then \(x^{-1}n\) centralizes the points of \(R\). By
  `mem_range_of_commute` it is a point of \(R\). By `D.weyl.torus`, its image in
  `D.G` is a point \(s\) of \(T\). With \(\iota\) the map induced by
  `D.p ≫ D.i ≫ D.incl`, this gives \(\iota(n) = \iota(x)\,s\). As the points of
  \(T\) commute, \(\iota(n)\) and \(\iota(x)\) conjugate them alike.
  `conjugatesTori_of_conj_eq` then moves the action on \(T\) from \(\iota(x)\)
  to \(\iota(n)\).

The fixed group case thus uses transport in the identity cover. It does not use
the [integral Frobenius coboundary](DiagramWeylLang.md).

## Lifts of the inclusions

`exists_coverLift` treats a homomorphism \(f : C \to G\) from a simply connected
group, and a simply connected derived cover \(d : D \to G\), \(\pi : E \to D\). It
gives \(g : C \to E\) with `g ≫ π ≫ d = f`. The identity of \(C\) is its derived
subgroup. Functoriality of derived subgroups (`IsDerivedSubgroup.map`,
[file](../../GroupScheme/Derived/Functoriality.md)) factors \(f\) through \(D\).
`SimplyConnectedHomLift.liftHom`
([file](../../GroupScheme/SimplyConnected/HomLift.md)) lifts the factor through
the central isogeny \(\pi\). This gives `first`, lifting `D.p ≫ D.i ≫ D.incl`
from `D.C`, and `second`, lifting `N.p ≫ N.d ≫ Q.point.twist.i` from `N.sc`.

## Integrality of the lifts

By `affinePointsTarget_mem_unramifiedUnit`, a homomorphism of integral models
carries unramified integral points to unramified integral points. This follows
from the description `mem_unramifiedUnit_iff` ([file](GeometricFixedCosetProof.md))
and the naturality `IntegralModel.genericPointMulEquiv_naturality`
([file](../../GroupScheme/IntegralModel/GenericPointGroup.md)). By
`unramifiedUnit_le_range`, unramified integral points are defined over
\(F^{\rm nr}\). By `affinePointsTarget_mem_range`, homomorphisms preserve
points defined over \(F^{\rm nr}\).

`integralFirst_of_comp` takes \(z\) in `unramifiedUnit D.L`. By `M.unramified`,
the point `first z` lies in `unramifiedUnit M.model` if two conditions hold.
First, its image in `D.G` lies in `unramifiedUnit D.M`. By `mapFirst` that image
is the image of \(z\) under `D.p ≫ D.i ≫ D.incl`. The model map `D.integral`
makes it unramified integral. Second, `first z` must be defined over
\(F^{\rm nr}\), and \(z\) is. `integralSecond_of_comp` argues the same way. There
`N.unramified` splits the hypothesis on \(z\), and the model map comes from
`Q.point.intersection`.

`diagramIntegralWeyl_of_transport` assembles these pieces into a
`DiagramIntegralWeyl` for every move and every pair of covers.
