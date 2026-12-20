import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProduct
import Langlands.Weil.Representation.Dual
import Langlands.Weil.Representation.Determinant

/-! # Reflection on presented archimedean Weil representations -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean

universe u v

/-- Given a presentation and an intertwiner from the contragredient onto a
second continuous Weil representation, the latter admits a presentation by
inverse blocks realizing epsilon reflection against the actual determinant. -/
def ArchimedeanDualStatement : Prop :=
  (∀ {V : FiniteRepresentation.ContinuousObjects.{0,u} ComplexWeil}
      {W : FiniteRepresentation.ContinuousObjects.{0,v} ComplexWeil}
      (P : ComplexPresentation V),
    FiniteRepresentation.Equiv (FiniteRepresentation.dual V.val) W.val →
    ∃ Q : ComplexPresentation W, Q.blocks = P.blocks.map ComplexCharacterData.inverse ∧
      ∀ (a : ℂˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) = ‖(a : ℂ)‖ → ∀ s : ℂ,
        P.epsilon a c hc s * Q.epsilon a c hc (1 - s) = V.val.determinantCharacter (-1)) ∧
  (∀ {V : FiniteRepresentation.ContinuousObjects.{0,u} RealWeil}
      {W : FiniteRepresentation.ContinuousObjects.{0,v} RealWeil}
      (P : RealPresentation V),
    FiniteRepresentation.Equiv (FiniteRepresentation.dual V.val) W.val →
    ∃ Q : RealPresentation W, Q.blocks = P.blocks.map dualRealBlock ∧
      ∀ (a : ℝˣ) (c : NNReal) (hc : 0 < c), (c : ℝ) ^ 2 = |(a : ℝ)| → ∀ s : ℂ,
        P.epsilon a c hc s * Q.epsilon a c hc (1 - s) = V.val.determinantCharacter RealWeil.j)

end Langlands.Endoscopy.GenericIntertwining
