# The two-place reduction for restricted cyclic lifting

`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReductionStatement.{uF, uE, uV, uW}`
says that `DiscreteSeriesSigmaLiftStatement`, `SigmaLiftSelfPairLFactorStatement`
and `CuspidalSigmaLiftExistenceStatement` imply
`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW}`. The
theorem `restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction` proves this
implication. The two field universes and the two presentation universes in the
conclusion are independent. The three local inputs are used with both fields and
the realized lower representation space in the base field universe `uF`, and with
the upper representation space in `uW`. This module does not prove the three local
statements.

## The restricted statement as a special case

`restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_twoSupercuspidalLift` proves
that [`CyclicPrimeTwoSupercuspidalLiftStatement.{uF, uE, uV, uW}`](CyclicPrimeTwoSupercuspidalLiftStatement.md)
implies `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW}`.

- The base field `F` is a CM field, so it is totally complex. Every infinite place
  of `E` therefore lies over a complex place of `F` and is unramified
  (`NumberField.InfinitePlace.isUnramified_iff`). This gives the instance
  `IsUnramifiedAtInfinitePlaces F E` of the general statement.
- `not_isNonsplitTwistStablePair_iff` writes the negated non-split twist-stable
  condition as four alternatives. `v` has two distinct places of `E` above it, or
  `S` has no supercuspidal component at `v` isomorphic to its twist by `η`, or one
  of the same two holds at `c(v)`. In the first two cases the general statement is
  applied with `a = v` and `b = c(v)`; in the last two with `a = c(v)` and `b = v`.
  The hypothesis `v ≠ c(v)` gives `a ≠ b`, and the supercuspidal components at `v`
  and `c(v)` give those at `a` and `b`.
- The general statement gives a cuspidal realization `T` over `E` with unitary
  central character whose class is a weak base change of the class of `S`.
  `IsobaricData.isUnitary_ofCuspidal`, with
  `isUnitarizable_of_hasUnitaryCentralCharacter`, and
  `IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff` turn this into the unitary
  singleton isobaric data asserted by the restricted statement.

The restricted statement's hypotheses on a global determinant self-twist and on
monomial origin are not used.

## The reduction

`restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction` composes
`cyclicPrimeTwoSupercuspidalLiftReduction`, which derives the general two-place
statement from the three local inputs (module
`Langlands.Automorphic.Unramified.CyclicPrimeTwoSupercuspidalLiftReduction`), with
the special case above.

## Source and scope

The conclusion is the Library's restricted existence statement corresponding to
Arthur–Clozel's Theorem III.4.2(a). It also assumes two supercuspidal places. The
proof is the simple trace formula argument described on the
[restricted lifting proposition](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md)
page, carried out for the general two-place statement. Arthur and Clozel prove the
unrestricted theorem by a different route. They start from the identity
(4.1) = (4.2) of the discrete parts of the two trace formulas, at printed
pp. 203–204 (James Arthur and Laurent Clozel, Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula, Annals of Mathematics Studies 120, 1989;
Theorem III.4.2(a) on printed p. 202; the proof of (a) ends on printed p. 206).

See also: [the two-place lifting statement](CyclicPrimeTwoSupercuspidalLiftStatement.md),
[its reduction](CyclicPrimeTwoSupercuspidalLiftReduction.md),
[restricted lifting proposition](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md).

For fields in the same universe, `exists_splitOrUnstable_lift_sameUniverse` is `exists_cyclicPrimeTwoSupercuspidalLift_sameUniverse`. [The two-place reduction](CyclicPrimeTwoSupercuspidalLiftReduction.md)
