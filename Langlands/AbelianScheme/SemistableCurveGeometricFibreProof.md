# Geometric fibres of a semistable curve: proof

The module `Langlands.AbelianScheme.SemistableCurveGeometricFibreProof`
proves `Langlands.AbelianScheme.SemistableCurveGeometricFibreStatement`
(`Langlands/AbelianScheme/SemistableCurveGeometricFibreStatement.lean`). The
theorem `semistableCurveGeometricFibre` has exactly this proposition as its
type, for every universe `u`. For a semistable curve `x : X ⟶ S`
(`IsSemistableCurve x`), an algebraically closed field `k` and a morphism
`t : Spec k ⟶ S`, the projection `pullback.snd x t` satisfies
`IsSemistableCurveOverField`.

## Base change of the fibre conditions

`isSemistableCurveOverField_of_isPullback` has the following data: an
algebraically closed field `K`, a field extension `k` of `K`, and
`p : Y ⟶ Spec K` locally of finite type and quasi-compact. Given a
cartesian square `P = Y ×_{Spec K} Spec k` with projections `a : P ⟶ Y` and
`b : P ⟶ Spec k`, `IsSemistableCurveOverField p` implies
`IsSemistableCurveOverField b`. The four conditions are proved as follows.

- Reduced. `K` is perfect, so the reduced scheme `Y` is geometrically
  reduced over `K`
  (`Langlands.AlgebraicGeometry.PotentialGeometricReduction.geometricallyReduced_of_perfectField`),
  and `P` is reduced.
- Connected. A connected scheme over an algebraically closed field is
  geometrically connected
  (`Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_isAlgClosed`),
  so `P` is connected.
- Dimension one. The local topological dimension of `P` at `q` equals that
  of `Y` at `a q`
  (`Langlands.AlgebraicGeometry.SchemeFiberGeometry.topologicalKrullDimAt_isPullback_fieldExtension`).
  The dimension of a space is the supremum of its local dimensions
  (`Langlands.AlgebraicGeometry.SchemeFiberGeometry.topologicalKrullDim_eq_iSup_at`).
  The map `a` is surjective, as a base change of the surjection
  `Spec k ⟶ Spec K`. So `topologicalKrullDim P = topologicalKrullDim Y = 1`.
- Points. Let `x` be a point of `P`. If the stalk map of `p` at `a x` is
  formally smooth, then `a x` lies in the smooth locus of `p` (Mathlib's
  `Scheme.Hom.mem_smoothLocus`; `p` is locally of finite presentation by
  `Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing`).
  The smooth locus of `b` is the inverse image of that of `p` because
  `Spec k ⟶ Spec K` is flat
  (`AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback`,
  Stacks Project Tag 02V4). So the stalk map of `b` at `x` is formally
  smooth. If `a x` is an ordinary double point, then so is `x`
  (`isOrdinaryDoublePoint_of_isPullback`,
  `Langlands.AbelianScheme.OrdinaryDoublePointBaseChange`).

## Implemented proof of the statement

Let `s` be the image of the closed point of `Spec k`.

1. `t` factors as `Spec k ⟶ Spec κ(s) ⟶ S` through the residue field
   embedding `ψ : κ(s) → k` given by Mathlib's `Scheme.descResidueField`
   (`Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField`).
   Since `k` is algebraically closed, `ψ` extends to
   `φ : AlgebraicClosure κ(s) → k` (`IsAlgClosed.lift`). With the algebra
   structure given by `φ`, the morphism `g = Spec.map φ` satisfies
   `g ≫ geometricPointAt S s = t`.
2. The morphism `a = pullback.lift (pullback.fst x t) (pullback.snd x t ≫ g)`
   and `pullback.snd x t` form a cartesian square over
   `pullback.snd x (geometricPointAt S s)` and `g`. This follows from
   `IsPullback.of_right`: the outer rectangle is the pullback square of `x`
   and `t`, and the right square is the pullback square of `x` and
   `geometricPointAt S s`.
3. `x` is proper, so its base change `pullback.snd x (geometricPointAt S s)`
   is locally of finite type and quasi-compact. Its fibre conditions are the
   hypothesis of `IsSemistableCurve x` at `s`, and
   `isSemistableCurveOverField_of_isPullback` gives the conclusion.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`, §9.2, Definition 6 (printed
pp. 245–246, PDF pp. 252–253), impose the fibre conditions of a semi-stable
curve on the fibres over all geometric points, and define ordinary double
points by the completed local ring. `IsSemistableCurve` imposes them on the
fibres over the algebraic closures of the residue fields. The proof shows
that this implies the conditions over every algebraically closed field.
Flatness of `x` is not used. The argument follows the outline in the
statement's Markdown: reducedness, connectedness, dimension, smoothness and
ordinary double points are preserved by the extension
`AlgebraicClosure κ(s) ⊆ k` of algebraically closed fields.
