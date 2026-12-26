import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalStages

/-! # General linear blocks with trivial residual group in even orthogonal induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

variable {m : ℕ} (c : EvenOrthogonal.Cuts (m + 1))

theorem glBlocks_mem_evenSO (a : c.Blocks ℂ) :
    leviHom .sp c ℂ (a, 1) ∈ evenSO m true ℂ := by
  rw [mem_evenSO_iff_preservesSplit]
  refine ⟨preservesSplit_leviHom c a 1 ?_, ?_⟩
  · rw [preservesSplit_iff]
    simp
  · rw [det_leviHom]
    simp

/-- The dual block embedding with identity on the middle block. -/
def evenGLEmbedding : c.Blocks ℂ →* evenSO m true ℂ :=
  ((leviHom .sp c ℂ).comp (MonoidHom.inl _ _)).codRestrict (evenSO m true ℂ)
    (glBlocks_mem_evenSO c)

/-- The image of the general linear block homomorphisms alone. -/
def evenGLParameter
    (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ) :
    ComplexWeil →* evenSO m true ℂ :=
  (evenGLEmbedding c).comp (MonoidHom.pi φ)

theorem coe_evenGLParameter
    (φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)
    (z : ComplexWeil) :
    (evenGLParameter c φ z : GeneralLinear (size .sp (m + 1)) ℂ) =
      leviHom .sp c ℂ ((fun k => φ k z), 1) := rfl

theorem evenGLParameter_evenParameter (χ : TorusCharacter (m + 1))
    (h : residualCharacter c χ = 1) :
    evenGLParameter c (fun k => glParameter (blockCharacter c χ k)) = evenParameter m χ := by
  ext z : 1
  apply Subtype.ext
  rw [coe_evenGLParameter, coe_evenParameter]
  have he : (fun j => torusValue χ z (residualCoord c j)) = 1 := by
    change torusValue (residualCharacter c χ) z = 1
    rw [h]
    rfl
  have ht := leviHom_diagonal c .sp (torusValue χ z)
  rw [he, map_one] at ht
  exact ht

theorem conjugateIn_evenGLParameter
    {φ φ' : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ' k z = g * φ k z * g⁻¹) :
    ConjugateIn (evenSO m true ℂ) (evenGLParameter c φ) (evenGLParameter c φ') := by
  choose g hg using hφ
  refine ⟨leviHom .sp c ℂ (g, 1), glBlocks_mem_evenSO c g, fun z => ?_⟩
  rw [coe_evenGLParameter, coe_evenGLParameter, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (funext fun k => hg k z) (by simp)

theorem isEvenParameter_evenGLParameter {d : Fin (m + 1) → ComplexCharacterData}
    (hd : IsUnitary (dataCharacter d)) (hr : residualCharacter c (dataCharacter d) = 1)
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹) :
    IsEvenParameter m (evenCutInduction c d) (evenGLParameter c φ) := by
  refine ⟨d, hd, evenCutInduction_equivalent c d, ?_⟩
  have h := conjugateIn_evenGLParameter c hφ
  rwa [evenGLParameter_evenParameter c _ hr] at h

/-- If the blocks exhaust all coordinates, there is no residual character condition. -/
theorem isEvenParameter_evenGLParameter_full (hl : c.last = m + 1)
    {d : Fin (m + 1) → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    {φ : (k : c.ends) → ComplexWeil →* Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ}
    (hφ : ∀ k, ∃ g : Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ, ∀ z,
      φ k z = g * glParameter (blockCharacter c (dataCharacter d) k) z * g⁻¹) :
    IsEvenParameter m (evenCutInduction c d) (evenGLParameter c φ) := by
  refine isEvenParameter_evenGLParameter c hd ?_ hφ
  funext i
  have hi := i.isLt
  exact (show False by omega).elim

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
