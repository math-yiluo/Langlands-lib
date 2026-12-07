import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalReduction
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityProof
import Langlands.BaseChange.CuspidalSigmaLiftExistenceProof

/-!
# Restricted supercuspidal descent by the twisted trace formula

This module proves the restricted supercuspidal descent
`RestrictedCyclicWeakBaseChangeSupercuspidalStatement` and its totally complex form
`RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement` at all four universe parameters.
Both proofs apply the reductions of
`Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalReduction`
to two Library theorems:

* `TraceFormula.cyclicBaseChangeEllipticTraceIdentity`, the elliptic twisted trace identity at
  a non-split place, obtained by comparing the simple trace formula with its twisted form
  (Arthur–Clozel 1989, Chapter 1, §6.3; Henniart–Lemaire 2011, II.6.3–II.6.13);
* `BaseChange.cuspidalSigmaLiftExistence`, the local descent of σ-stable supercuspidal
  representations (Henniart–Lemaire 2011, II.4.12, Remarque).

See the paired Markdown.
-/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- The restricted supercuspidal descent B5r: let `E/F` be cyclic of prime degree and unramified
at the infinite places, and let `v ≠ v'` be finite places of `F`, each with a single place `w`,
`w'` of `E` above it. If a cuspidal class over `F` with unitary central character has a cuspidal
weak base change to `E` that is supercuspidal at `w` and at `w'`, then it is supercuspidal at
`v`. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidal :
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW} :=
  restrictedCyclicWeakBaseChangeSupercuspidal_of_ellipticTraceIdentity.{uF, uE, uV, uW}
    TraceFormula.cyclicBaseChangeEllipticTraceIdentity.{uF, uE, uV, uW}
    BaseChange.cuspidalSigmaLiftExistence.{uF, uE, uF, uE}

/-- The restricted supercuspidal descent B5r over a totally complex base field. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidalTC :
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW} :=
  restrictedCyclicWeakBaseChangeSupercuspidalTC_of_ellipticTraceIdentity.{uF, uE, uV, uW}
    TraceFormula.cyclicBaseChangeEllipticTraceIdentity.{uF, uE, uV, uW}
    BaseChange.cuspidalSigmaLiftExistence.{uF, uE, uF, uE}

end Langlands.Automorphic.Unramified
