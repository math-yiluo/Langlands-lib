import Langlands.Endoscopy.GenericIntertwining.LambdaPowers
import Langlands.Endoscopy.GenericIntertwining.ConjugateLambda
import Langlands.LocalFactor.NonabelianDualityProof
import Langlands.LocalFactor.Inductive.SystemInductionCorrectionProof
import Langlands.LocalFactor.CommonClosureDualityInduction
import Langlands.Weil.Representation.CharacterLineDual

/-! # Extension constants at a reciprocity lift of minus one -/

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem VirtualRepresentation

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)

include hε in
/-- A determinant evaluated at a lift of `-1` squares to one, including
for induced quadratic characters. The lift need not have order two. -/
theorem determinant_sq_of_neg_one (E : Extension F) (ψ : AdditiveCharacter F E)
    (μ : HaarMeasure F E) (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1)
    (x : Virtual.{u,v} F E) :
    ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E) x w ^ 2 = 1 := by
  have hψ : oppositeCharacter F E (oppositeCharacter F E ψ) = ψ := by
    let := (fieldData F E).topology
    apply HarmonicAnalysis.UnitaryAdditiveCharacter.ext
    intro a
    rw [oppositeCharacter_apply, oppositeCharacter_apply, neg_neg]
  have hh := epsilon_neg F e ε hε E (oppositeCharacter F E ψ) μ w hw x
  rw [hψ, epsilon_neg F e ε hε E ψ μ w hw x, ← mul_assoc, ← sq] at hh
  exact mul_right_cancel (hh.symm.trans (one_mul _).symm)

/-- At the center, replacing the additive character by its opposite
and taking the contragredient inverts the Langlands constant. -/
theorem constant_mul_opposite_dual (E : Extension F) (ψ : AdditiveCharacter F E)
    (μ : SelfDualMeasure F E ψ) (x : Virtual.{u,v} F E) :
    conditionalLanglandsConstant F e ε hε E ψ μ x *
      conditionalLanglandsConstant F e ε hε E (oppositeCharacter F E ψ)
        (oppositeMeasure F E ψ μ) (ExactGrothendieckGroup.continuousDual x) = 1 := by
  have hh := dualFunctionalEquation.{u,v}.2 F e ε hε E ψ μ.val μ.val μ.property x (1/2)
  rw [show (1 : ℂ) - 1/2 = 1/2 by norm_num] at hh
  exact hh

/-- The quotient defining the extension constant is inverted by negating
its additive character. -/
theorem extensionLambda.mul_opposite (E L : Extension F) (h : E.field ≤ L.field)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (ν : SelfDualMeasure F L (traceCharacter F E L h ψ)) :
    extensionLambda F e ε hε E L h ψ μ ν *
      extensionLambda F e ε hε E L h (oppositeCharacter F E ψ)
        (oppositeMeasure F E ψ μ) (oppositeTraceMeasure F E L h ψ ν) = 1 := by
  have ht : ExactGrothendieckGroup.continuousDual (trivialLine.{u,v} F L) = trivialLine F L := by
    unfold trivialLine
    rw [ExactGrothendieckGroup.continuousDual_characterClass]
    rfl
  have h₁ := constant_mul_opposite_dual F e ε hε E ψ μ (induce F E L h (trivialLine F L))
  have h₂ := constant_mul_opposite_dual F e ε hε L _ ν (trivialLine F L)
  rw [continuousDual_induce, ht] at h₁
  rw [ht] at h₂
  unfold extensionLambda
  rw [mul_mul_mul_comm, h₁, one_mul, ← mul_inv]
  unfold conditionalLanglandsConstant at h₂ ⊢
  simp only [oppositeTraceMeasure, oppositeMeasure, trace_oppositeCharacter] at h₂ ⊢
  rw [h₂, inv_one]

/-- The permutation determinant and the fourth-power identity used for
both kinds of reduced roots in AGIKMS, Lemma A.6.1. -/
theorem lambdaPowers : LambdaPowersStatement.{u,v} := by
  intro p hp F e ε hε E L h ψ μ ν w hw
  have hd := determinant_sq_of_neg_one F e ε hε E ψ μ.val w hw
    (induce F E L h (trivialLine F L))
  have hh := extensionLambda.mul_opposite F e ε hε E L h ψ μ ν
  rw [extensionLambda.opposite F e ε hε E L h ψ μ ν
    (Inductive.systemInductionCorrection F) w hw, mul_left_comm, ← sq] at hh
  have hs := mul_left_cancel (hh.trans ((sq _).symm.trans hd).symm)
  exact ⟨hs, by rw [show 4 = 2 * 2 by rfl, pow_mul, hs, hd]⟩

end Langlands.Endoscopy.GenericIntertwining
