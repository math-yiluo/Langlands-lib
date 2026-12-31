import Langlands.Endoscopy.MW.SplitCenter
import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Invariant rational characters and the twisted split center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Archimedean

open SimultaneousTransfer MW RealTorusSpace

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- A rational character evaluated on a real cocharacter of the fixed split center. -/
def splitEval (C : SplitCenter θ) (χ : rationalCharacters G) : C.parameters →ₗ[ℝ] ℝ :=
  pair C.torus (1 ⊗ₜ[ℤ] characterRestrict C.i χ)

/-- The character action is periodic and every real additive functional on
rational characters has a unique representative on the invariant characters. -/
def SplitCharacterDualityStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ →
    (∃ n : ℕ, 0 < n ∧ ∀ χ, (characterRestrict θ.hom)^[n] χ = χ) ∧
    ∀ (C : SplitCenter θ) (f : rationalCharacters G →+ ℝ),
      ∃! v : C.parameters, ∀ χ, characterRestrict θ.hom χ = χ → splitEval C χ v = f χ

end Langlands.Endoscopy.Archimedean
