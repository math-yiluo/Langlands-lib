import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerMultiplicitySingletonReductionTCProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityTCProof
import Langlands.Global.Arithmetic.HarrisProposition48IsobaricInvarianceTCProof

/-!
# Proof of the reduction of the restricted exact-stabilizer singleton branch

Proves `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement`
through the totally complex reduction
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC`. The totally
complex premises of the totally complex target come from those of the general target: the
totally complex spectral rigidity and isobaric invariance are the theorems
`cuspidalSpectralRigidityTC` and `proposition48IsobaricInvarianceTC`, the totally complex
cyclic stable descent is the unrestricted one at a totally complex base, and the totally
complex form of B5r is B5r, whose instance `IsUnramifiedAtInfinitePlaces F E` holds over a
totally complex `F`.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

/-- B5r implies its totally complex form: over a totally complex `F` every infinite place
of `E` lies over a complex place of `F`, so it is unramified over `F`
(`NumberField.InfinitePlace.isUnramified_iff`), which gives the instance
`IsUnramifiedAtInfinitePlaces F E` that B5r assumes. -/
theorem restrictedCyclicWeakBaseChangeSupercuspidalTC_of_restrictedCyclicWeakBaseChangeSupercuspidal
    (h : RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun w => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  exact h F E

end Langlands.Automorphic.Unramified

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The exact target
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement`: the
totally complex reduction applied to the totally complex forms of the premises of the
general target. The unrestricted spectral rigidity and isobaric invariance premises are not
used. -/
theorem proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReduction :
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement.{uF, uV} := by
  intro hRHW hSel hThm12 _ _ hDesc hB5r hB7 hBridge
  exact proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC hRHW hSel
    hThm12 cuspidalSpectralRigidityTC proposition48IsobaricInvarianceTC
    (fun F E _ _ _ _ _ _ _ _ _ => hDesc F E)
    (restrictedCyclicWeakBaseChangeSupercuspidalTC_of_restrictedCyclicWeakBaseChangeSupercuspidal
      hB5r)
    hB7 hBridge

end Langlands.Global.Harris
