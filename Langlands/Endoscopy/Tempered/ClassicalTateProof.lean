import Langlands.Endoscopy.Tempered.ClassicalTateStatement
import Langlands.Endoscopy.Tempered.ClassicalWeilProof
import Langlands.LocalFactor.Abelian.QuadraticEpsilonProof

noncomputable section

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

theorem classicalTate : ClassicalTateStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ
  have eval := fun b : F.Carrierˣ =>
    quadraticEpsilon T ψ μ b (hilbertQuasicharacter b) (fun _ => rfl)
  have product : ∀ C : CartanLines F.Carrier, tateProduct T ψ μ C = epsilonProduct ψ C := by
    intro C
    simp only [tateProduct, eval, UnitaryAdditiveCharacter.scale_one,
      div_self (weilIndexOne_ne_zero ψ), one_pow, one_mul, epsilonProduct, epsilonValue]
  refine ⟨product, ?_⟩
  intro C C₁ C₂ h h₀ h₁ h₂ V V' _ _ _ _ _ _ _ _ _ _ β β' e e' he he'
  rw [product, product, product]
  exact ((classicalWeil ψ).2 C C₁ C₂ h h₀ h₁ h₂ β β' e e' he he').2.2

end Langlands.Endoscopy.Tempered
