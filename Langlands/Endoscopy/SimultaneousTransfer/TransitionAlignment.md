# Testing the alignment of an auxiliary transition

`TransitionCharacter.aligned_iff` characterizes the alignment used in
[TransitionOrbit](TransitionOrbit.md) for transitions constructed from
a [character](TransitionCharacter.md). The application is the change of
auxiliary data on stable orbital classes in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 p. 34,
I.2.5 p. 38 and I.2.6 p. 40
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The criterion below is derived in the coordinates of the two charts.

For **any** origin and nonzero initial value of the multiplier, alignment
is equivalent to the conjunction of two conditions.

* `ChartIso.Volumes` asks for equality of volumes of a compact set with
  nonempty interior and its inverse image under the group isomorphism.
  It asks for the same comparison on the neutral centralizers of the
  projections of every pair of regular lifts with corresponding base
  points. The compact set may depend on the pair.
* `TransitionCharacter.JointKernel` asks that the character take value
  one on $RP^{-1}$ when $P,R$ are simultaneous rational lifts related by
  joint conjugation over the algebraic closure. Joint conjugation uses
  conjugators whose projections correspond by the linear part of the
  chart isomorphism.

## Geometry and measures

`ChartIso.adjointAt_comp` intertwines the twisted adjoint automorphisms.
Applying the Lie functor gives intertwined endomorphisms under a linear
equivalence, so `movingDet_equiv` gives equal moving determinants.
Taking normalized absolute values and square roots proves
`ChartIso.discriminant`.

The isomorphism also transports the subgroup functor of fixed points.
The transported representative and the given representative on the second
side have the same image of the rational points of their identity
components, by `neutralPoints_eq_of_isRepresentedBy`. This gives the
membership equivalence `neutral_iff` and restricts the group isomorphism
to `neutralEquiv`. This restriction is the unique map over the group
isomorphism. No choice of coordinates on the centralizers is needed.

For each isomorphism, the pushforward is again a Haar measure.
`Measure.haarMeasure_unique` writes it and the target measure as
multiples of the same measure normalized on the specified compact set.
Thus one volume comparison suffices. Conversely, preservation gives the
comparison on any such compact set. The neutral subgroups are closed,
so their rational point spaces are locally compact.

## Conjugation and the multiplier

The chart carries projected rational orbits to projected rational
orbits. Lift the two corresponding conjugators to rational points of
the auxiliary groups using surjectivity. After scalar extension, these
lifts witness joint geometric conjugation by `ChartIso.joint_rational`.
For joint conjugates $P,R$, the identity
$w(R)=\chi(RP^{-1})w(P)$ turns the kernel condition into equality of
the weights, including on rational orbits. Conversely, cancellation
recovers the kernel condition from the stable clause of alignment.
Neither direction depends on the initial normalization of $w$.
