import Langlands.LocalFactor.LanglandsNormalizationStatement
import Langlands.LocalFactor.NonabelianDualityProof
import Langlands.LocalFactor.CommonClosureRankOneSpectral
import Langlands.Endoscopy.GenericIntertwining.ConjugateLambda

/-! # The contragredient product at a fixed additive character

Tate's (3.6.8), `ε_L(V, ψ) ε_L(V*, ψ) = det V(-1)`, for a supplied common-closure
local-constant system, obtained from the spectral dual functional equation and the
change of additive character `ψ ↦ ψ(-·)`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open CommonClosureSpectralAnalytic LocalFactor.NonabelianSystem VirtualRepresentation
open ExactGrothendieckGroup

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
  (E : Extension F) (w : weilSubgroup F E)

/-- The determinant of a virtual Weil class, evaluated at a Weil element. -/
def weilDetAt : Virtual.{u,v} F E →+ Additive ℂˣ where
  toFun x := Additive.ofMul (determinantCharacter (ContinuousPredicate F E) x w)
  map_zero' := congrArg Additive.ofMul (determinantCharacter_zero_apply _ _)
  map_add' x y := congrArg Additive.ofMul (determinantCharacter_add_apply _ x y _)

/-- The spectral character `ω_s` is trivial at a Weil element whose reciprocity
image is `-1`: it is the square of `ω_(s/2)`, which factors through reciprocity. -/
theorem spectral_at_neg_one (hw : reciprocityUnits F e E w = -1) (s : ℂ) :
    character F E s w = 1 := by
  let := (fieldData F E).topology
  have hs : character F E (s/2) w ^ 2 = 1 := by
    rw [← weilCharacter_fieldCharacterEquiv F e E (character F E (s/2))]
    change fieldCharacterEquiv F e E (character F E (s/2)) (reciprocityUnits F e E w) ^ 2 = 1
    rw [hw, ← map_pow, neg_one_sq, map_one]
  have hh : character F E s = character F E (s/2) * character F E (s/2) := by
    unfold character
    rw [← SpectralTwist.character_add, add_halves]
  rw [hh, ContinuousMonoidHom.mul_apply, ← sq, hs]

/-- Spectral twisting leaves the determinant at a Weil element whose reciprocity
image is `-1` unchanged. -/
theorem determinant_virtualTwist_neg_one (hw : reciprocityUnits F e E w = -1) (s : ℂ)
    (x : Virtual.{u,v} F E) :
    determinantCharacter (ContinuousPredicate F E) (virtualTwist F E s x) w =
      determinantCharacter (ContinuousPredicate F E) x w := by
  let d := (weilDetAt.{u,v} F E w).toIntLinearMap
  have he : d.comp (virtualTwist F E s).toLinearMap = d := by
    apply ExactGrothendieckGroup.hom_ext (ContinuousPredicate F E)
    intro c
    induction c using Quotient.inductionOn with
    | h A =>
      change Additive.ofMul (determinantCharacter (ContinuousPredicate F E)
          (SpectralTwist.virtual (baseDegree F E) (baseCardinality F) (baseCardinality_pos F) s
            (ofRepresentation (ContinuousPredicate F E) A)) w) =
        Additive.ofMul (determinantCharacter (ContinuousPredicate F E)
          (ofRepresentation (ContinuousPredicate F E) A) w)
      apply congrArg Additive.ofMul
      apply Units.ext
      rw [SpectralTwist.virtual_ofRepresentation, determinantCharacter_ofRepresentation_apply,
        determinantCharacter_ofRepresentation_apply]
      change LinearMap.det ((character F E s w : ℂ) • A.val.representation w) =
        LinearMap.det (A.val.representation w)
      rw [spectral_at_neg_one F e E w hw s, Units.val_one, one_smul]
  exact congrArg Additive.toMul (LinearMap.congr_fun he x)

/-- Tate (3.6.8) for the Langlands constant of a supplied system. -/
theorem contragredientProduct : LanglandsNormalization.ContragredientProductStatement.{u,v} F := by
  intro e ε hε E
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  intro ψ μ w hw x
  have hψ : oppositeCharacter F E (oppositeCharacter F E ψ) = ψ := by
    apply HarmonicAnalysis.UnitaryAdditiveCharacter.ext
    intro a
    rw [oppositeCharacter_apply, oppositeCharacter_apply, neg_neg]
  have h := dualFunctionalEquation.{u,v}.2 F e ε hε E (oppositeCharacter F E ψ)
    μ.val μ.val (oppositeMeasure F E ψ μ).property x (1/2)
  rw [show (1 : ℂ) - 1/2 = 1/2 by norm_num] at h
  change ε E (oppositeCharacter F E ψ) μ.val (virtualTwist F E (1/2) x) *
    ε E (oppositeCharacter F E (oppositeCharacter F E ψ)) μ.val
      (virtualTwist F E (1/2) (continuousDual x)) = 1 at h
  rw [hψ] at h
  have hneg := epsilon_neg F e ε hε E (oppositeCharacter F E ψ) μ.val w hw
    (virtualTwist F E (1/2) x)
  rw [hψ, determinant_virtualTwist_neg_one F e E w hw] at hneg
  unfold conditionalLanglandsConstant conditionalDeligneValue
  rw [hneg, mul_assoc, h, mul_one]

end Langlands.Endoscopy.GenericIntertwining
