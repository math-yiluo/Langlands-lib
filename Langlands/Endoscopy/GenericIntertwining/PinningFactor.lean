import Langlands.Endoscopy.GenericIntertwining.InversionSign
import Langlands.LocalFactor.CommonClosureRankOneSpectral

/-! # Determinant for a change of pinning on the spectral side -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.GradedPair

open Langlands.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open LocalFactor.CommonClosureSpectral LocalFactor.CommonClosureGammaAnalytic
open LocalFactor.NonabelianSystem VirtualRepresentation InversionField

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (ν : ∀ k : InversionField F E, SelfDualMeasure F k.val
      (traceCharacter F E k.val k.property ψ))
    (Φ : GeometricFrobenius F E) (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1)
    (a : GradedPair.{u,v} F E)

/-- The determinant of the underlying Weil action at a chosen lift. -/
def det : ℂˣ := ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
    (underlyingClass F E a.pair a.cont) w

/-- Package the actual WD gamma representative with its weight. -/
def grade : ShahidiGrade :=
  ⟨a.weight, a.positive, gammaExpression F e ε hε E ψ μ.val a.pair a.cont Φ⟩

include hw hε in
private theorem character_one (s : ℂ) : (character F E s w : ℂ) = 1 := by
  rw [CommonClosureSpectralAnalytic.character_eq_norm_exp F e E hε.1, hw,
    Units.val_neg, Units.val_one]
  have hm : (fieldData F E).normalizedAbs (-1) = 1 := by
    have ht := (fieldData F E).normalizedAbs_mul (-1) (-1)
    rw [neg_one_mul, neg_neg, (fieldData F E).normalizedAbs_one] at ht
    nlinarith [(fieldData F E).normalizedAbs_nonneg (-1)]
  rw [hm, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

include hw hε in
theorem det_twist (s : ℂ) :
    ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
      (virtualTwist F E s (underlyingClass F E a.pair a.cont)) w = det F E w a := by
  apply Units.ext
  unfold virtualTwist underlyingClass det ContinuousPredicate
  rw [SpectralTwist.virtual_ofRepresentation,
    ExactGrothendieckGroup.determinantCharacter_ofRepresentation_apply]
  unfold underlyingClass
  rw [ExactGrothendieckGroup.determinantCharacter_ofRepresentation_apply]
  change LinearMap.det ((character F E s w : ℂ) • a.pair.toFiniteRepresentation.representation w) = _
  rw [character_one F E e ε hε w hw s, one_smul]

include hw in
theorem epsilon_opposite (s : ℂ) :
    epsilon F E e ε hε (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ) Φ a s =
      det F E w a * epsilon F E e ε hε ψ μ Φ a s := by
  unfold epsilon conditionalEpsilonValue conditionalDeligneValue
  simp only [oppositeMeasure]
  rw [epsilon_neg F e ε hε E ψ μ.val w hw, det_twist F E e ε hε w hw, mul_assoc]

include hw in
theorem grade_opposite (s : ℂ) :
    (grade F E e ε hε (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ) Φ a).eval s =
      (det F E w a : ℂ) * (grade F E e ε hε ψ μ Φ a).eval s := by
  change gamma F E e ε hε _ _ Φ a s = _ * gamma F E e ε hε ψ μ Φ a s
  rw [gamma_eq, gamma_eq, epsilon_opposite F E e ε hε ψ μ Φ w hw, Units.val_mul,
    mul_assoc, mul_div_assoc]

variable (l : List (GradedPair.{u,v} F E)) (x : ArthurLine (InversionField F E))

/-- Determinant of the full graded action divided by the sign from the
inversion fields. -/
def pinningFactor : ℂˣ :=
  (l.map (det F E w)).prod / baseSign.{u,v} F E w x

include hw in
theorem product_opposite (s : ℂ) :
    ((l.map (grade F E e ε hε (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ) Φ)).map
      (fun b => b.eval s)).prod =
      ((l.map (det F E w)).prod : ℂˣ).val *
        ((l.map (grade F E e ε hε ψ μ Φ)).map (fun b => b.eval s)).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, ih,
      grade_opposite F E e ε hε ψ μ Φ w hw]
    exact mul_mul_mul_comm ..

include hw in
/-- Simultaneous change of the character in the Weyl constant and in every
Weil–Deligne gamma factor, with no regularity assumption on the argument. -/
theorem shahidi_opposite (d z : ℂ) :
    x.shahidi (conjugate F E e ε hε ψ μ ν)
      (l.map (grade F E e ε hε (oppositeCharacter F E ψ) (oppositeMeasure F E ψ μ) Φ)) d z =
    (pinningFactor F E w l x : ℂ) *
      x.shahidi (constants F E e ε hε ψ μ ν) (l.map (grade F E e ε hε ψ μ Φ)) d z := by
  unfold ArthurLine.shahidi pinningFactor
  rw [product_opposite F E e ε hε ψ μ Φ w hw,
    weyl_conjugate F E e ε hε ψ μ ν w hw, Units.val_mul, Units.val_div_eq_div_val,
    div_eq_mul_inv, mul_inv]
  ac_rfl

end Langlands.Endoscopy.GenericIntertwining.GradedPair
