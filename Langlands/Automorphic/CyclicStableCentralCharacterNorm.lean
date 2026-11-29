import Langlands.Automorphic.CuspidalOperatorUnitaryMultiplicityOneReduction
import Langlands.Automorphic.OperatorArithmeticTransportClasses
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Global.Arithmetic.CyclicInvariantHeckeNormPullback

/-! # Central characters of cyclically stable cuspidal realizations -/

noncomputable section

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open Langlands.ClassFieldTheory.Global
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient E)] {r : ℕ}

omit [NumberField F] in
private theorem centralCharacter_invariant_of_stable (T : CuspidalOperatorRealization E r)
    (ξ : HeckeCharacter E) (hξ : T.HasCentralCharacter ξ) (τ : E ≃ₐ[F] E)
    (hT : T.isoClass.IsGaloisStable τ) :
    ∀ a, ξ (relativeIdeleClassAut F E τ a) = ξ a := by
  let e := τ.toRingEquiv
  let T' := T.arithmeticComap e
  have hclass : T.isoClass = T'.isoClass :=
    (CuspidalOperatorRealization.IsoClass.isArithmeticTransport_iff_eq e _ _).mp hT
  obtain ⟨B⟩ := (T.isoClass_eq_iff T').mp hclass
  have h₁ : T'.HasCentralCharacter (HeckeCharacter.comap e ξ) :=
    (T.arithmeticComap_hasCentralCharacter_iff e ξ).mpr hξ
  have h₂ : T'.HasCentralCharacter ξ := OperatorRealization.Equivalence.hasCentralCharacter B hξ
  obtain ⟨_, _, huniq⟩ := T'.realization.existsUnique_hasCentralCharacter T'.irreducible
  have hχ : HeckeCharacter.comap e ξ = ξ := (huniq _ h₁).trans (huniq _ h₂).symm
  intro a
  exact congrArg (fun χ : HeckeCharacter E => χ a) hχ

/-- The unitary central character of a cyclically stable cuspidal realization
is the norm pullback of a unitary character of the base. -/
def CyclicStableCentralCharacterNormStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l r : ℕ) (T : CuspidalOperatorRealization E r),
    IsCyclicAlgebra σ l → HasUnitaryCentralCharacter T → T.isoClass.IsGaloisStable σ →
    ∃ χ : HeckeCharacter F, (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      T.HasCentralCharacter (χ.normComp (L := E))

/-- Uniqueness of the central character makes it invariant under the generator.
Cyclicity then permits the idele-class norm argument. -/
theorem cyclicStableCentralCharacterNorm : CyclicStableCentralCharacterNormStatement.{u} := by
  intro F E _ _ _ _ _ _ σ l r T hcyc hT hstable
  let : IsGalois F E := hcyc.isGalois
  have hcard : orderOf σ = Nat.card (E ≃ₐ[F] E) := by
    rw [IsGalois.card_aut_eq_finrank, hcyc.2.1, hcyc.2.2.2.1]
  let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_orderOf_eq_card σ hcard
  have hgen : Subgroup.zpowers σ = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hcard]
  let S : Subgroup (E ≃ₐ[F] E) :=
    { carrier := {τ | T.isoClass.IsGaloisStable τ}
      one_mem' := CuspidalOperatorRealization.IsoClass.isGaloisStable_one T.isoClass
      mul_mem' := by
        intro a b ha hb
        change T.isoClass.IsGaloisStable a at ha
        change T.isoClass.IsGaloisStable b at hb
        exact ha.mul hb
      inv_mem' := by
        intro a ha
        change T.isoClass.IsGaloisStable a at ha
        exact ha.inv }
  have hσ : σ ∈ S := hstable
  have hS : S = ⊤ := top_le_iff.mp (hgen ▸ Subgroup.zpowers_le.mpr hσ)
  obtain ⟨ξ, hu, hξ⟩ := hT
  have hinv (τ : E ≃ₐ[F] E) : ∀ a, ξ (relativeIdeleClassAut F E τ a) = ξ a :=
    centralCharacter_invariant_of_stable T ξ hξ τ (show τ ∈ S from hS.symm ▸ Subgroup.mem_top τ)
  obtain ⟨χ, hχ, hnorm⟩ := HeckeCharacter.cyclicInvariantHeckeNormPullback F E ξ hu hinv
  exact ⟨χ, hχ, hnorm.symm ▸ hξ⟩

end Langlands.Automorphic
