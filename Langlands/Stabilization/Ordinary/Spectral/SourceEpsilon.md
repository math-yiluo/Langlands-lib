# The source epsilon map in ordinary valuation coordinates

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a),
pp. 29–30, (3.1), and §4, proof of Lemma 4.3, pp. 56–57, use the
weighted defect and its local expansion. Compare Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4,
pp. 975–978, including the Schwartz assertion (6). The central
integrals after VIII.2.2 (1), pp. 957–958, motivate the criterion
below. We use the convention of `Twisted.epsilon` and `Realizes`,
with regular values given by the endoscopic minus ordinary weighted
row. The comparison map $\theta$ denotes the term left after removal
of the compact correction.

## Transport of the realization

Let $M$ be the Levi source with identity twist. The parameters
`ordinarySourceParameters` keep the invariant, its fibres and the
class indices, and compose the height with `ordinaryLogEquiv`.
`ordinarySource_realizes` transports all the clauses of `Realizes`.

* Regular values agree by `ordinaryClassEquiv_eval`. For uniqueness,
  pull a proposed class back by the bijection and apply the original
  uniqueness.
* Given a geometric evaluation in the valuation chart, precompose
  each of its functionals with `ordinaryClassEquiv`. The equality of
  height components shows that this is a geometric evaluation in the
  logarithmic chart. The original equality on supported distributions
  now gives the transported one.
* The correction stays compact by `ordinaryClassEquiv_ofCompact`.
  Applying `ordinaryTestEquiv` to the linear representatives preserves
  the underlying functions and hence their bi-invariance.

`ordinarySourceEpsilon` applies the equivalence to `Twisted.epsilon`
for the given `ComparisonInputs`. The theorem
`ordinarySourceEpsilon_realizes` assumes the corresponding source
realization on the original logarithmic image.

## Criterion for central averaging

Suppose the ambient twist is also the identity. Fix a common regular
point and a central subgroup $C$ with compact ambient height fibres.
Use the inverse image $Z$ of $C$ in the Levi. Assume the weighted
difference on the common regular locus is unchanged by restricting
the input to the logarithmic height of the embedded Levi point.
`leviHeight_point` identifies this height with the affine projection
of the Levi height. Applying `epsilon_coset_of_slice` and
`theta_coset_of_slice` with `sourceLeviProjection` proves
`sourceEpsilon_cosets` for both classes.

For a smooth unitary character of $Z$ and a family of linear forms
on the compact source quotient, retain the forms satisfying its
translation law. Then `ordinarySourceEpsilon_periodizable` proves
that each of the following two membership conditions is equivalent
to the original logarithmic epsilon class being Schwartz for the
retained forms.

* Its image under `ordinaryClassEquiv` belongs to `periodizableClasses`.
* The image of the comparison class under `ordinaryClassEquiv`
  belongs to `periodizableClasses`.

Indeed `ordinaryClassEquiv_periodizable` splits each condition into
the coset assertion just proved and the Schwartz estimate.
`epsilon_schwartz_iff_theta` identifies the two estimates. This
argument does not prove the analytic estimate or the initial
geometric realization.
