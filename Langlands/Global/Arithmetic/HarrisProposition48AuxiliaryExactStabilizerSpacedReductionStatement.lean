import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement

/-!
# The restricted multiplicity inputs imply the one-place spaced Proposition 4.8

Two implications. Their premises are, verbatim, the twenty-two-input premises of
`Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement` and
`Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement` (module
`HarrisProposition48MultiplicityStatement`). Their conclusion is
`Proposition48AuxiliaryExactStabilizerSpacedStatement`: Harris (1998), Proposition 4.8,
for the one-place problems with condition (4.12), even real degree and weights at
distance at least two. Proposition definitions only.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic LocalFactor.CommonClosure
open Langlands.Automorphic.Unramified Langlands.GaloisRepresentation

/-- The premise of `Proposition48ExactStabilizerRestrictedMultiplicityReductionStatement`,
unchanged, implies Proposition 4.8 for the one-place problems with condition (4.12), even
real degree and weights at distance at least two
(`Proposition48AuxiliaryExactStabilizerSpacedStatement`). -/
def Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionStatement : Prop :=
  (Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV} ∧
    Proposition48AuxiliaryParityNormalizationStatement.{uF} ∧
    Proposition48AuxiliaryParityUntwistStatement.{uF, uV} ∧
    Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV} ∧
    Proposition48MackeyStepStatement.{uF} ∧
    Proposition48ExactStabilizerMackeyInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerParityInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerDistinctnessStatement.{uF, uV} ∧
    Proposition48ExactStabilizerMultiplicityPrimeBranchStatement.{uF, uV} ∧
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV} ∧
    Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} ∧
    CuspidalSpectralRigidityStatement.{0, uV} ∧
    Proposition48IsobaricInvarianceStatement.{uV} ∧
    CyclicRegularInductionStatement.{0, 0, uV, uV} ∧
    CyclicRegularOrbitLiftStatement.{0, 0, uV, uV} ∧
    CyclicStableDescentStatement.{0, 0, uV, uV} ∧
    CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} ∧
    TowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} ∧
    CyclicPrimeIsobaricBaseChangeStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} ∧
    CuspidalComplexParameterBridgeTCStatement.{0}) →
  Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}

/-- The premise of `Proposition48ExactStabilizerRestrictedMultiplicityReductionTCStatement`,
unchanged, implies Proposition 4.8 for the one-place problems with condition (4.12), even
real degree and weights at distance at least two
(`Proposition48AuxiliaryExactStabilizerSpacedStatement`). -/
def Proposition48AuxiliaryExactStabilizerSpacedRestrictedReductionTCStatement : Prop :=
  (Proposition48ExactStabilizerAuxiliaryRankOneStatement.{uF, uV} ∧
    Proposition48AuxiliaryParityNormalizationStatement.{uF} ∧
    Proposition48AuxiliaryParityUntwistStatement.{uF, uV} ∧
    Proposition48ExactStabilizerParameterUntwistStatement.{uF, uV} ∧
    Proposition48MackeyStepStatement.{uF} ∧
    Proposition48ExactStabilizerMackeyInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerParityInheritanceStatement.{uF} ∧
    Proposition48ExactStabilizerDistinctnessTCStatement.{uF, uV} ∧
    Proposition48ExactStabilizerMultiplicityPrimeBranchTCStatement.{uF, uV} ∧
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV} ∧
    Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} ∧
    CuspidalSpectralRigidityTCStatement.{0, uV} ∧
    Proposition48IsobaricInvarianceTCStatement.{uV} ∧
    CyclicRegularInductionTCStatement.{0, 0, uV, uV} ∧
    CyclicRegularOrbitLiftTCStatement.{0, 0, uV, uV} ∧
    CyclicStableDescentTCStatement.{0, 0, uV, uV} ∧
    CyclicWeakInductionSupercuspidalTCStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uV, uV} ∧
    TowerBaseChangeHeckeComponentTCStatement.{0, 0, uV, uV} ∧
    CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} ∧
    RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} ∧
    CuspidalComplexParameterBridgeTCStatement.{0}) →
  Proposition48AuxiliaryExactStabilizerSpacedStatement.{uF, uV}

end Langlands.Global.Harris
