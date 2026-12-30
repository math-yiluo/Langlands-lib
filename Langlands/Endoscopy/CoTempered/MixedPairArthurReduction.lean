import Langlands.Endoscopy.CoTempered.MixedPairCore
import Langlands.Endoscopy.CoTempered.MixedPairStrings

/-! # Arthur's action on a product of two Arthur rows, from the realization by strings -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear TwistedGL MixedOperators
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure

universe u t l

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The realization of the two inducing representations by unitary row quotients of
centered discrete-series strings gives AGIKMS Theorem 1.9.1 for a product of two rows. -/
theorem mixedPairArthur_of_strings (hS : MixedPairStringsStatement.{u,t,l}) :
    MixedPairArthurStatement.{u,t,l} := by
  intro p _ F E σ hσ hc ψW hψ ν c hcorr m₁ m₂ m d₁ d₂ d Y₁ Y₂ Y P Q R h₁ h₂ h ι
  obtain ⟨A, τ, hds, hU⟩ := hS ψW ν c hcorr P.rep Q.rep h₁ h₂ h P.parameter Q.parameter
  have hw : ∀ i : Fin (BlockShape.ofPair _ _ h₁ h₂ h).length,
      ((Equiv.swap (0 : Fin 2) (1 : Fin 2))⁻¹ i).rev = i := by
    intro i
    fin_cases i <;> rfl
  have hs : (![0, 0] : Fin (BlockShape.ofPair _ _ h₁ h₂ h).length → ℂ) = 0 := by
    funext i
    fin_cases i <;> rfl
  exact twistedValue_eq_arthur.{u,l} σ hσ hc ψW hψ ν R.pos
    (D := BlockShape.ofPair _ _ h₁ h₂ h) (Fin.cases h₁ (Fin.cases h₂ finZeroElim)) hw A τ hds
    (J₀ := pairBlocks.{u,l} h₁ h₂ h P.rep Q.rep) hU
    (Fin.cases P.action (Fin.cases Q.action finZeroElim))
    (Fin.cases P.twists (Fin.cases Q.twists finZeroElim))
    (Fin.cases P.normalized (Fin.cases Q.normalized finZeroElim))
    (pairEquivalences.{u,l} σ hσ hc h₁ h₂ h P.rep Q.rep P.action P.twists Q.action Q.twists)
    (Fin.cases (fun _ => rfl) (Fin.cases (fun _ => rfl) finZeroElim))
    R.normalized R.irreducible hs ι

end Langlands.Endoscopy.CoTempered
