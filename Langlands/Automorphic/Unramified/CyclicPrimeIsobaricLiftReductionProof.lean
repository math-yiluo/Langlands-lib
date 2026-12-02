import Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftReductionStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof
import Langlands.Automorphic.CuspidalUnitaryForm

/-! # Proof of the reduction of Arthur–Clozel III.4.2(a) to the joint rank induction -/

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Automorphic.CuspidalOperatorRealization

/-- The going-up clause of the joint rank induction gives the cuspidal lift of a unitary
cuspidal class that is not a determinant self-twist by the norm-kernel character, and
Euler constituent recovery over the upper field makes it the only unitary isobaric weak
base change. -/
theorem cyclicPrimeIsobaricLiftReduction :
    CyclicPrimeIsobaricLiftReductionStatement.{uF, uE, uV, uW} := by
  intro hInduction hRecovery F E _ _ _ _ _ _ _ _ hPrime η hη r S hCentral hTwist
  classical
  let _ : Fact (Module.finrank F E).Prime := ⟨hPrime⟩
  let _ : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  obtain ⟨T, hUpperCentral, _, hBaseChange⟩ :=
    ((hInduction F E hPrime σ hσ η hη (r + 1) (Nat.succ_pos r)).1 r S rfl hCentral).1 hTwist
  have hBC := (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff.{uF, uE, uV, uW}
    T.isoClass S.isoClass).mpr hBaseChange
  refine ⟨T.isoClass, IsobaricData.isUnitary_ofCuspidal.mpr
    (T.isUnitarizable_of_hasUnitaryCentralCharacter hUpperCentral), fun D _ => ⟨fun h => ?_, ?_⟩⟩
  · exact IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery hRecovery h hBC
  · rintro rfl
    exact hBC

end Langlands.Automorphic.Unramified
