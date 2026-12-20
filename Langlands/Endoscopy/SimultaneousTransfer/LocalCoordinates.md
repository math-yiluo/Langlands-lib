# Orbital spaces and the maps on their quotients

This is an assembly of the local constructions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4 pp. 34–35, I.2.5–6 pp. 38–40, I.3.1 pp. 56–57,
I.3.2–4 pp. 59–63 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The integral convention follows [ParabolicIntegral](ParabolicIntegral.md)
and [AuxiliaryLevi](AuxiliaryLevi.md).

Over a fixed nonarchimedean local field, `SourceSpace` packages a
twisted group in rational coordinates, the data of [Source](Source.md)
and convergence of its orbital integrals. `StableSpace` includes both
groups in an auxiliary central extension, the twists, the data of
[Stable](Stable.md), convergence, coherent orbital measures, central
invariance of the measures and their compatibility under geometric
conjugation of neutral tori. The two `tests` abbreviations use the
corresponding orbital forms and fixed Haar coordinates.

`DescentLaws` collects the analytic and geometric implications used to
define the maps in characteristic zero. The source
construction uses the Levi Jacobian, discriminant and separation
statements. The stable construction also uses covariance, restriction
of rational classes, the auxiliary torus, orbital and test assertions,
and stable separation. Changes of auxiliary data use correspondence
of classes, density of paired lifts and local constancy. For individual
transfer one also uses strong density.

`DescentLaws.of_restriction` uses the proofs of the [Jacobian](LeviJacobian.md),
[discriminant](LeviDiscriminant.md), [source separation](LeviSeparation.md),
[stable covariance](StableCovariance.md), [auxiliary torus](AuxiliaryTorus.md)
and [auxiliary test](AuxiliaryTest.md) assertions. It takes stable class
restriction, the auxiliary orbital formula, stable separation, transition of
classes, density of paired lifts, stable local constancy and strong density
as hypotheses.

* `LocalMatching` contains a geometric norm chart, factors and their
  relative and character laws, compatible measures and finite
  transversals. Its `rows` choose consistent transversals as in
  [TransitionRows](TransitionRows.md). Local constancy and density
  imply determination by these rows. Given individual existence of
  matching tests, `transferDescent` supplies the unique map on classes
  and `LocalMatching.isTransfer` verifies its equation.
* `SourceLevi.constant` uses `SourceRestriction.descent` with
  `parabolicOrbit` and `parabolicTest`. `TargetLevi.restrict` uses
  `StableRestriction.descent` for the two auxiliary extensions, with
  the same central character under restriction and compatible measures.
  In each case `eval` and `onTests` recover the regular evaluation
  formula and the test integral from the characterization of the
  unique map.
* A `Symmetry` uses an aligned transition and chart isomorphism.
  `Symmetry.action` is the stable equivalence furnished by
  `Transition.Aligned.descent`. Again `eval` and `onTests` recover its
  multiplier and action on test classes. `Symmetries` specifies a set
  of these changes including a representative of the identity and
  closed under composition and right inverse modulo the stable kernel.
  `Symmetries.group` proves that their images form a subgroup by
  lifting arbitrary classes to tests, applying these three hypotheses
  and using invertibility for the inverse law.

The constructions take the local groups, twists, measures and
normalizations as data. The module does not classify the endoscopic
data or establish existence of matching tests.
