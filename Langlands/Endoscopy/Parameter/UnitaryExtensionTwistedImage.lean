import Langlands.Endoscopy.Parameter.UnitaryExtensionProof
import Langlands.Endoscopy.Parameter.ParityCharacterTwist

/-! # The image of unitary restriction followed by a character twist -/

namespace Langlands.Endoscopy.Parameter

open Matrix

/-- The inverse character undoes a twist on the representation itself. -/
theorem characterTwist_inv {Γ : Type*} [Group Γ] {N : ℕ}
    (ρ : Γ →* GL (Fin N) ℂ) (χ : Γ →* ℂˣ) :
    characterTwist (characterTwist ρ χ) χ⁻¹ = ρ := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.scalar (Fin N) (χ⁻¹ g) *
    (GeneralLinearGroup.scalar (Fin N) (χ g) * ρ g) = ρ g
  rw [MonoidHom.inv_apply, map_inv, inv_mul_cancel_left]

namespace UnitaryExtension

/-- The twist multiplies the matrix sign by the character value at the lift square. -/
theorem twistedImage : TwistedImageStatement := by
  intro W _ H l N hN χ κ _ hχ hd τ
  have cancel : characterTwist (characterTwist τ χ⁻¹) χ = τ := by
    have h := characterTwist_inv τ χ⁻¹
    rw [inv_inv χ] at h
    exact h
  have image_iff : (∃ s : Section H l.index N, characterTwist s.restrict χ = τ) ↔
      Extendible l.index (characterTwist τ χ⁻¹) := by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, (characterTwist_inv s.restrict χ).symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by rw [hs, cancel]⟩
  have untwist := image_iff.trans (extension W H l N hN (characterTwist τ χ⁻¹)).2
  have shift := (parityCharacterTwist H l.data N (characterTwist τ χ⁻¹) χ hχ).2.2.1
    ((-1 : ℂ) ^ (N - 1))
  rw [cancel, hd] at shift
  exact ⟨(untwist.trans shift.symm).trans (parityMatrix H l.data N τ _), untwist⟩

end UnitaryExtension
end Langlands.Endoscopy.Parameter
