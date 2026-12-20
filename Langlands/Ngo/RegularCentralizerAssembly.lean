import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularProof
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.CharacteristicDilationReduction
import Langlands.Ngo.LieLocusDilationReduction
import Langlands.Ngo.RegularCentralizerDilationReduction
import Langlands.Ngo.ToralCentralizerProof
import Langlands.Ngo.RegularCentralizerTwistReduction
import Langlands.Ngo.RegularOrbitGerbeReduction
import Langlands.Ngo.RegularGerbeCoherenceReduction
import Langlands.GroupScheme.SectionTwistConstraintsProof
import Langlands.GroupScheme.SectionTwistCoherenceProof
import Langlands.GroupScheme.SectionTwistPullbackProof

/-! # Regular centralizers and the action of their torsors -/

universe u

namespace Langlands.Ngo

open GroupScheme GroupScheme.ActionStabilizer

/-- Combine the split regular centralizer and neutralization results with
the action laws for balanced products on each parameter fibre. -/
theorem regularCentralizer_results_of_inputs (ho : RegularOrbitStatement.{u})
    (hr : LieRegularStatement.{u}) (hrs : LieRegularSemisimpleStatement.{u}) :
    RegularCentralizerComparisonStatement.{u} ∧ RegularOrbitGerbeStatement.{u} ∧
    RegularGerbeCoherenceStatement.{u} ∧ RegularCentralizerTwistStatement.{u} ∧
    SectionTorsorTwistMapStatement.{u} ∧ SectionTwistConstraintsStatement.{u} ∧
    SectionTwistCoherenceStatement.{u} ∧ SectionTwistPullbackStatement.{u} ∧
    CharacteristicDilationStatement.{u} ∧ RegularCentralizerDilationStatement.{u} ∧
    LieLocusDilationStatement.{u} := by
  have hc := regularCentralizerComparison_of_inputs ho hr hrs toralCentralizer
  have hd := characteristicDilation_of_regularSemisimple hrs
  exact ⟨hc, regularOrbitGerbe_of_inputs ho hr FppfTorsor.twistedTorsorStatement,
    regularGerbeCoherence_of_inputs ho hr FppfTorsor.twistedTorsorStatement,
    regularCentralizerTwist_of_inputs hc FppfTorsor.twistedTorsorStatement,
    sectionTorsorTwistMap, sectionTwistConstraints, sectionTwistCoherence,
    sectionTwistPullback, hd, regularCentralizerDilation_of_inputs ho hd hc,
    lieLocusDilation_of_inputs hr hd⟩

/-- The split comparison, regular gerbe, twisting, pullback and dilation laws. -/
theorem regularCentralizer_results :
    RegularCentralizerComparisonStatement.{u} ∧ RegularOrbitGerbeStatement.{u} ∧
    RegularGerbeCoherenceStatement.{u} ∧ RegularCentralizerTwistStatement.{u} ∧
    SectionTorsorTwistMapStatement.{u} ∧ SectionTwistConstraintsStatement.{u} ∧
    SectionTwistCoherenceStatement.{u} ∧ SectionTwistPullbackStatement.{u} ∧
    CharacteristicDilationStatement.{u} ∧ RegularCentralizerDilationStatement.{u} ∧
    LieLocusDilationStatement.{u} :=
  regularCentralizer_results_of_inputs regularOrbit lieRegularStatement lieRegularSemisimpleProof

end Langlands.Ngo
