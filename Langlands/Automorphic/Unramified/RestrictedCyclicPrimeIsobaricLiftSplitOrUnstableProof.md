# Restricted cyclic weak lifting outside the non-split twist-stable case

`restrictedCyclicPrimeIsobaricLiftSplitOrUnstable` proves
[`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement`](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md)
at its universe parameters `uF, uE, uV, uW`, which are independent. The base field
lives in `uF`, the extension field in `uE`, and the spectral presentations over
the two fields in `uV` and `uW`.

## The proof

The theorem applies `restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction`
([two-place reduction for restricted lifting](RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction.md))
to three local theorems, each used with both local fields and the lower
representation space in `uF` and with the upper representation space in `uW`:

- [`discreteSeriesSigmaLift`](../../BaseChange/DiscreteSeriesSigmaLiftProof.md), which proves
  [`DiscreteSeriesSigmaLiftStatement`](../../BaseChange/DiscreteSeriesSigmaLiftStatement.md);
- [`sigmaLiftSelfPairLFactor`](../../BaseChange/SigmaLiftSelfPairLFactor.md), which proves
  [`SigmaLiftSelfPairLFactorStatement`](../../BaseChange/SigmaLiftSelfPairLFactorStatement.md);
- [`cuspidalSigmaLiftExistence`](../../BaseChange/CuspidalSigmaLiftExistenceProof.md), which proves
  [`CuspidalSigmaLiftExistenceStatement`](../../BaseChange/CuspidalSigmaLiftExistenceStatement.md).

The reduction is the composition of two results.

1. `cyclicPrimeTwoSupercuspidalLiftReduction`
   ([two-place reduction for cyclic weak lifting](CyclicPrimeTwoSupercuspidalLiftReduction.md))
   derives
   [`CyclicPrimeTwoSupercuspidalLiftStatement`](CyclicPrimeTwoSupercuspidalLiftStatement.md)
   from the three local statements. This is the cyclic weak lift of prime degree
   for a cusp with unitary central character that is supercuspidal at two distinct
   finite places `a` and `b`, with `a` split or twist-unstable for a Hecke
   character `η` with norm kernel `E`, over an extension unramified at the
   infinite places. The split or twist-unstable place `a` carries the cusp tests
   and `b` carries the elliptic tests. The comparison is the factored simple
   trace comparison at a fixed level, after replacing the extension by an
   isomorphic field in the base universe and twisting the cusp to be trivial on
   the split centre. The comparison equates the lower spherical fibre sum over
   the base field with the matching upper spherical fibre sum over the extension,
   up to a scalar. The nonzero lower spherical fibre sum therefore yields an
   upper summand with the matching spherical characters. Its cuspidal
   realization supplies the lift, which is transported back by the inverse twist
   and arithmetic pullback.
2. `restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_twoSupercuspidalLift`
   specializes it to the conjugate pair `v`, `c(v)`. A totally complex base field
   makes the extension unramified at the infinite places, and
   `not_isNonsplitTwistStablePair_iff` chooses which of `v` and `c(v)` serves as
   `a`. The cuspidal lift with unitary central character gives unitary singleton
   isobaric data.

The global determinant self-twist and monomial-origin hypotheses of the statement
are not used.

## Source

The statement is the Library's restricted form of the existence part of
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Theorem III.4.2(a), printed p. 202. Arthur and Clozel
prove the theorem from the identity (4.1) = (4.2) of the discrete parts of the
two trace formulas, printed pp. 203–204. The proof here uses the simple trace
formulas instead, which the two supercuspidal places permit.
