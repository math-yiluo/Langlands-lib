import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement

/-!
# Reduction of the monomial cyclic transfer with an auxiliary local twist condition

The one-place spaced form of Harris's Proposition 4.8 and the existence clause of
Arthur–Clozel III.4.2(a) outside the non-split twist-stable case imply the spaced
monomial cyclic transfer with the local twist condition at the auxiliary place.
-/

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

universe uF uE uV uW

/-- The general cyclic lift implies the restriction with the local twist condition
by the existence form of the lift at a conjugate pair. -/
theorem restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_cyclicPrimeIsobaricLift
    (h : CyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime η hη v hv r S hS hsc hscc hnot _ D _ _ _ ξ hξ hπ
  exact restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift h
    F E hprime η hη v hv r S hS hsc hscc hnot D ξ hξ hπ

end Langlands.Automorphic.Unramified

namespace Langlands.Global

universe uK uW uP

/-- The two premises give monomial cyclic transfer when, outside the containment case,
the norm-kernel twist changes the isomorphism class of each supercuspidal component at
`Ps.v`. -/
def HenniartMonomialCyclicTransferLocallyUnstableReductionStatement : Prop :=
  Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
  Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{0, 0, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}

end Langlands.Global
