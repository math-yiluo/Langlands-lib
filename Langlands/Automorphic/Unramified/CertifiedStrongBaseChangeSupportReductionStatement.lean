import Langlands.Automorphic.Unramified.StrongBaseChangeSupportReductionStatement
import Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement

/-!
# B5 and B6 from strong cyclic base change, given certified local cyclic base change

Four implications. Each has `Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement`
(local cyclic base change of prime degree certified by σ-lifts, at one universe
instantiation) as its premise and one of the reductions of B5 and B6 to strong cyclic base
change on support (Arthur–Clozel 1989, Theorem III.5.1) of
`Langlands.Automorphic.Unramified.StrongBaseChangeSupportReductionStatement` as its
conclusion. Statements only; see the paired Markdown.
-/

namespace Langlands.Automorphic.Unramified

/-- Certified local cyclic base change of prime degree, with local fields in `uF` and local
representation spaces in `max uF uE`, implies the reduction of B5
(`CyclicWeakBaseChangeSupercuspidalStatement`) to strong cyclic base change on support. -/
def CyclicWeakBaseChangeSupercuspidalCertifiedReductionStatement.{uF, uE, uV, uW} : Prop :=
  Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE} →
    CyclicWeakBaseChangeSupercuspidalReductionStatement.{uF, uE, uV, uW}

/-- Certified local cyclic base change of prime degree, at the same levels, implies the
reduction of the totally complex form of B5 to strong cyclic base change on support. -/
def CyclicWeakBaseChangeSupercuspidalCertifiedReductionTCStatement.{uF, uE, uV, uW} : Prop :=
  Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uF, max uF uE} →
    CyclicWeakBaseChangeSupercuspidalReductionTCStatement.{uF, uE, uV, uW}

/-- Certified local cyclic base change of prime degree, with local fields and local
representation spaces in the universe `uK` of the tower's levels, implies the reduction of B6
(`TowerBaseChangeHeckeComponentStatement`) to strong cyclic base change on support. -/
def TowerBaseChangeHeckeComponentCertifiedReductionStatement.{uF, uK, uV, uW} : Prop :=
  Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uK, uK} →
    TowerBaseChangeHeckeComponentReductionStatement.{uF, uK, uV, uW}

/-- Certified local cyclic base change of prime degree, at the same levels, implies the
reduction of the totally complex form of B6 to strong cyclic base change on support. -/
def TowerBaseChangeHeckeComponentCertifiedReductionTCStatement.{uF, uK, uV, uW} : Prop :=
  Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uK, uK} →
    TowerBaseChangeHeckeComponentReductionTCStatement.{uF, uK, uV, uW}

end Langlands.Automorphic.Unramified
