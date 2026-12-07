# Changing the real class of a rational Harris similitude

`IsUnitaryConjAtEveryFinitePlace` relates two rational similitudes when their
underlying units are conjugate by a unitary element of
\((E_v\otimes_E A)^\times\) at each finite place \(v\) of the totally real
field \(E\). It is an equivalence relation. Simultaneous conjugation by a
rational similitude preserves the relation because the local unitary subgroup
identifies with the kernel of the local similitude multiplier.

The theorem `exists_rationalRepresentative_atInfinity` takes a rational
similitude \(\gamma\) in the division case and a real point \(x\) stably
conjugate to its real image. It uses
`NumberFieldUnitaryConjugateRepresentativesStatement` with \(\gamma\) as
the input at each finite place and the projection of \(x\) as the input at
each real place. Stable real conjugacy gives ambient conjugacy of those
projections. It also gives equal multipliers, so the ratio of \(x\) to
the real image of \(\gamma\) is unitary. Its projections show that the
prescribed points have the required local multiplier. The rational
representative has the multiplier of \(\gamma\) and its finite local unitary
classes. The real local unitary conjugators assemble into a real conjugator
to \(x\).
[Rational representatives of local unitary conjugacy classes](../../Algebra/CentralSimple/NumberFieldUnitaryConjugateRepresentativesStatement.md)

The theorem `isConj_of_isConj_real_of_unitaryConj_finite` gives uniqueness up
to rational conjugacy. Real conjugacy supplies an ambient rational
transporter in the division algebra. Under the Harris rank alternative a
real conjugator can be chosen unitary and projected to each real completion.
The local-global Gram argument on the centralizer of the source then gives
a rational unitary conjugator.
[Local-global unitary conjugacy in the centralizer](HarrisKottwitzUnitaryConjugacyHasse.md)
