import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement
import Langlands.Automorphic.Unramified.CyclicPrimeTwoSupercuspidalLiftReduction

/-! # The two-place reduction for restricted cyclic lifting

The restricted lifting statement outside the non-split twist-stable case is a special case of
the cyclic weak lift of a cusp that is supercuspidal at two places: take the conjugate pair as
the two places, with the split or twist-unstable one first. With the reduction of the general
statement, this leaves the three local sigma-lift inputs.
-/

noncomputable section

namespace Langlands.Automorphic.Unramified

open Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.Automorphic.CuspidalOperatorRealization

universe uF uE uV uW

/-- The two-place lift over fields of the same universe. -/
alias exists_splitOrUnstable_lift_sameUniverse := exists_cyclicPrimeTwoSupercuspidalLift_sameUniverse

/-- The restricted lifting statement outside the non-split twist-stable case follows from the
cyclic weak lift of a cusp that is supercuspidal at two places, at the same universes. Of the
conjugate pair, the place that splits or carries no twist-stable supercuspidal component comes
first. -/
theorem restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_twoSupercuspidalLift
    (h : CyclicPrimeTwoSupercuspidalLiftStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hp η hη v hv r S hS hvSC hwSC _ hnot _ _ _ _ _ _ _
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  obtain ⟨T, hT, hBC⟩ : ∃ T : CuspidalOperatorRealization E r, HasUnitaryCentralCharacter T ∧
      IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass := by
    rcases (not_isNonsplitTwistStablePair_iff E η S v).mp hnot with h' | h' | h' | h'
    · exact h F E hp η hη r S hS v _ hv hvSC hwSC (Or.inl h')
    · exact h F E hp η hη r S hS v _ hv hvSC hwSC (Or.inr h')
    · exact h F E hp η hη r S hS _ v hv.symm hwSC hvSC (Or.inl h')
    · exact h F E hp η hη r S hS _ v hv.symm hwSC hvSC (Or.inr h')
  exact ⟨T.isoClass, IsobaricData.isUnitary_ofCuspidal.mpr
    (T.isUnitarizable_of_hasUnitaryCentralCharacter hT),
    (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff.{uF, uE, uV, uW} _ _).mpr hBC⟩

/-- The three local sigma-lift inputs suffice for the four-universe restricted cyclic weak
lifting statement outside the non-split twist-stable case. -/
def RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReductionStatement : Prop :=
  DiscreteSeriesSigmaLiftStatement.{uF, uF, uF, uW} →
  SigmaLiftSelfPairLFactorStatement.{uF, uF, uF, uW} →
  CuspidalSigmaLiftExistenceStatement.{uF, uF, uF, uW} →
  RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW}

/-- Compose the reduction of the two-place lift to the local inputs with its specialization to
the conjugate pair. -/
theorem restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction :
    RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReductionStatement.{uF, uE, uV, uW} :=
  fun hExist hSelf hConverse =>
    restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_twoSupercuspidalLift
      (cyclicPrimeTwoSupercuspidalLiftReduction hExist hSelf hConverse)

end Langlands.Automorphic.Unramified
