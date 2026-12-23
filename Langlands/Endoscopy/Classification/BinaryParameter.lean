import Langlands.Endoscopy.Classification.BinaryCharacters

/-! # Rank-one description of every split binary parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- In the standard representation the two weights are inverse, and neither
special linear group acts. -/
def BinaryWeight (e : ReciprocityCandidate F) (ψ : (binaryIndex F).Param)
    (χ : QuasiCharacter F) : Prop :=
  ∃ A : ARep nonarchimedean (localWeilGroup F) 2, aClassOf A = ψ.val ∧
    ∀ w d a, (A.val ((w,d),a)).val =
      !![(χ (reciprocityHom F e w) : ℂ), 0; 0, (↑(χ (reciprocityHom F e w)) : ℂ)⁻¹]

/-- The weight is unitary and unique up to inversion, including when it
agrees with its inverse. The trace uses the coordinates of the torus tests. -/
def BinaryParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param),
    (binaryIndex F).Tempered ψ ∧ (binaryIndex F).CoTempered ψ ∧
    (∃ χ, BinaryWeight F e ψ χ) ∧
    ∀ χ, BinaryWeight F e ψ χ →
      (∀ t, ‖(χ t : ℂ)‖ = 1) ∧
      (∀ η, BinaryWeight F e ψ η → η = χ ∨ η = χ⁻¹) ∧
      ∀ A : ARep nonarchimedean (localWeilGroup F) 2, aClassOf A = ψ.val →
        ∀ w, LinearMap.trace ℂ _ (wdCoordinates.{0} 2 (aWeil A.val w).val) =
          (χ (reciprocityHom F e w) : ℂ) + (↑(χ (reciprocityHom F e w)) : ℂ)⁻¹

end Langlands.Endoscopy.Classification
