import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeIntegral
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointRoots
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGrade

/-! # Dimensions of the restricted adjoint blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned LiftScalar ClassicalAdjoint
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open scoped _root_.Matrix Classical NNReal

variable {κ : Kind} {n : ℕ} {L : Levi κ n} {β : Weight n} {t : Twist}

namespace ClassicalAdjoint

theorem restrict_injective (h : L.splitCenter = ⊤) : Function.Injective (restrict L) := by
  intro x y he
  ext i
  have hi : axis i ∈ L.splitCenter := by rw [h]; trivial
  have he' := congrFun he (axis i)
  rw [restrict_eval _ _ hi, restrict_eval _ _ hi] at he'
  simpa [axis] using he'

theorem lines_singleton (h : L.splitCenter = ⊤) (hβ : β ∈ positiveWeights L) :
    (lines L β).card = 1 := by
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
  apply Finset.card_eq_one.mpr
  refine ⟨α, ?_⟩
  ext x
  rw [lines, Finset.mem_filter, Finset.mem_singleton, (restrict_injective h).eq_iff]
  exact ⟨And.right, fun he => ⟨he.symm ▸ hα, he⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] {η : G →ₜ* ℂˣ}
  (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η)

theorem constituent_rank (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    (constituent hη ht φ β).toFiniteRepresentation.rank = (lines L β).card := by
  let b := rootFibreBasis (A := adjointPair hη ht φ) (adjointLiftEquiv hη ht φ) hL hβ
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_coe _)

end ClassicalAdjoint

namespace ArchimedeanClassical.RelativeGrading

open ArchimedeanFactors

variable {P : Path (Weight n)} (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L)
  (hβ : β ∈ P.P₁)

section Real

variable (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component) (hφ : φ.Bounded)

local notation "J" => φ.toClassical hL ht component_square P h₁ RealWeil.j
local notation "H" => φ.toClassical_compact component_square ht hL hφ P h₁ RealWeil.j

/-- The real Weil model of a weight before choosing an additive character. -/
def realModelAt (β : Weight n) : RealBlocks :=
  RealBlocks.ofCompact ((J).realPresentationsOfCompact H β) (H β)

include hβ in
theorem real_rank :
    realRank (realModelAt hL h₁ ht φ hφ β).blocks = (lines L β).card := by
  change realRank (((J).realPresentationsOfCompact H β).blocks) = _
  rw [← RealPresentation.rank_eq]
  exact constituent_rank component_square ht φ hL (h₁ hβ)

private theorem real_one (X : RealBlocks) (h : realRank X.blocks = 1) :
    ∃ (χ : RealCharacterData) (hχ : χ.exponent.re = 0), X = RealBlocks.singleCharacter χ hχ := by
  obtain ⟨xs, hu⟩ := X
  cases xs with
  | nil => simp [realRank] at h
  | cons x xs =>
    cases x with
    | induced =>
      simp [realRank, RealBlock.rank] at h
      omega
    | character χ =>
      cases xs with
      | nil => exact ⟨χ, hu (.character χ) (by simp), rfl⟩
      | cons y ys =>
        cases y <;> simp [realRank, RealBlock.rank] at h

include hβ in
theorem real_single (h : L.splitCenter = ⊤) :
    ∃ (χ : RealCharacterData) (hχ : χ.exponent.re = 0),
      realModelAt hL h₁ ht φ hφ β = RealBlocks.singleCharacter χ hχ := by
  apply real_one
  rw [real_rank hL h₁ hβ ht φ hφ, lines_singleton h (h₁ hβ)]

end Real

section Complex

variable (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)

local notation "J" => φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
local notation "H" => φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)

/-- The complex Weil model of a weight before choosing an additive character. -/
def complexModelAt (β : Weight n) : ComplexBlocks :=
  ComplexBlocks.ofCompact ((J).complexPresentationsOfCompact H β) (H β)

include hβ in
theorem complex_length :
    (complexModelAt hL h₁ ht φ hφ β).blocks.length = (lines L β).card := by
  change ((J).complexPresentationsOfCompact H β).blocks.length = _
  rw [← ComplexPresentation.rank_eq]
  exact constituent_rank (one_pow 2) ht φ hL (h₁ hβ)

private theorem complex_one (X : ComplexBlocks) (h : X.blocks.length = 1) :
    ∃ (χ : ComplexCharacterData) (hχ : χ.exponent.re = 0),
      X = ComplexBlocks.singleCharacter χ hχ := by
  obtain ⟨xs, hu⟩ := X
  obtain ⟨χ, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from h)
  exact ⟨χ, hu χ (by simp), rfl⟩

include hβ in
theorem complex_single (h : L.splitCenter = ⊤) :
    ∃ (χ : ComplexCharacterData) (hχ : χ.exponent.re = 0),
      complexModelAt hL h₁ ht φ hφ β = ComplexBlocks.singleCharacter χ hχ := by
  apply complex_one
  rw [complex_length hL h₁ hβ ht φ hφ, lines_singleton h (h₁ hβ)]

end Complex
end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
