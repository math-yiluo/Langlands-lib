import Langlands.Automorphic.Unramified.StrongBaseChangeSupportReductionStatement
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeSupercuspidalCertifiedReduction
import Langlands.Automorphic.Unramified.TowerBaseChangeHeckeComponentCertifiedReduction
import Langlands.BaseChange.CertifiedLocalCyclicBaseChange

/-!
# B5 and B6 from strong cyclic base change on support

Certified local cyclic base change supplies the local premise of each certified reduction,
giving B5, B6 and their totally complex forms from strong cyclic base change on support.
-/

universe uF uE uK uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- B5 follows from strong cyclic base change on support. -/
theorem cyclicWeakBaseChangeSupercuspidalReduction :
    CyclicWeakBaseChangeSupercuspidalReductionStatement.{uF, uE, uV, uW} :=
  cyclicWeakBaseChangeSupercuspidalCertifiedReduction.{uF, uE, uV, uW}
    Langlands.BaseChange.certifiedLocalCyclicBaseChange.{uF, max uF uE}

/-- The totally complex form of the B5 reduction. -/
theorem cyclicWeakBaseChangeSupercuspidalReductionTC :
    CyclicWeakBaseChangeSupercuspidalReductionTCStatement.{uF, uE, uV, uW} :=
  cyclicWeakBaseChangeSupercuspidalCertifiedReductionTC.{uF, uE, uV, uW}
    Langlands.BaseChange.certifiedLocalCyclicBaseChange.{uF, max uF uE}

/-- B6 follows from strong cyclic base change on support. -/
theorem towerBaseChangeHeckeComponentReduction :
    TowerBaseChangeHeckeComponentReductionStatement.{uF, uK, uV, uW} :=
  towerBaseChangeHeckeComponentCertifiedReduction.{uF, uK, uV, uW}
    Langlands.BaseChange.certifiedLocalCyclicBaseChange.{uK, uK}

/-- The totally complex form of the B6 reduction. -/
theorem towerBaseChangeHeckeComponentReductionTC :
    TowerBaseChangeHeckeComponentReductionTCStatement.{uF, uK, uV, uW} :=
  towerBaseChangeHeckeComponentCertifiedReductionTC.{uF, uK, uV, uW}
    Langlands.BaseChange.certifiedLocalCyclicBaseChange.{uK, uK}

end Langlands.Automorphic.Unramified
