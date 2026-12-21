# Conjugate rows in a tower of twisted Levis

The source grading prescribes orbital values on a representative Levi and
zeros on certain other Levis. `LocalFamily.LeviTowers.prescribed_conj`
gives the character law on intersections of the resulting ambient orbits.
This is a sufficient criterion for consistency of the prescriptions in the
lifting argument of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.2 (2)–(4), pp. 77–79. It uses the orbital
description of constant terms in I.3.1, p. 57.

## Operators and hypotheses

For [nested Levi subgroups](LeviTowers.md), `normalizes_of_range` verifies
the orbital action condition whenever each chosen operator comes from a
normalizing subgroup acting on tests. Use the inverse of a representative
to express the row transformation. `constant_mem_fixed` then shows that
constant terms are fixed. Given coherent ambient measures, `withWeyl`
takes the images of the [rational Weyl actions](WeylAction.md) as the
operator groups. `normalizes_withWeyl` verifies the action condition for
this choice.

Call a common regular row of a proper Levi \(M_p\) *interior* if no
rational conjugate inside \(M_p\) lies on a regular row of any of its
specified further Levis. `Separated p` imposes two geometric hypotheses
on the ambient rational conjugates of such a row.

* If a conjugate is again a common regular row of \(M_p\), the conjugating
  element belongs to its twisted rational normalizer.
* No conjugate is a common regular row of a Levi of strictly higher
  degree, or of a different representative of equal degree.

## Proof of consistency

Assume the descent laws. For a Weyl-fixed cuspidal class, `fixed_eval`
expresses invariance of the class as a weighted equality of evaluations.
If the evaluation is nonzero, `interior_of_ne` rules out an intersection
with any further Levi. Indeed, apply `fixed_eval` to the conjugating
element of \(M_p\) itself and evaluate the corresponding constant term,
which vanishes by cuspidality.

Thus a nonzero prescribed value can only move to a row of the same Levi,
by `Separated`. The normalizer action there gives the multiplier
\(\omega(g)^{-1}\) on moving a point by \(g\). If the initial value is
zero and the final value were nonzero, applying the preceding argument
to \(g^{-1}\) would give a contradiction. This proves `prescribed_conj`
for all rows, including repeated orbits and zero prescriptions.
