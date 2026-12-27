import Langlands.Endoscopy.Rigid.Global.DivisorNorm
import Langlands.Endoscopy.Rigid.Global.FiniteCup
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Pairing a torus divisor with place ratios

Evaluation on degree-zero cocharacter divisors for the Tate cup product
in Kaletha, *Global rigid inner forms*, §§3.1 and 3.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois CocharacterData Finsupp
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {i : Index F} {S T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "X" => i.PlacesAbove ιF
local notation "Y" => Ylat F (AlgebraicClosure F) T
local notation "B" => affinePoints T.toGrp (CommAlgCat.of F (AlgebraicClosure F))

/-- Fix a reference place and evaluate each cocharacter at the corresponding
ratio to this place. -/
def divisorEval (b : X) (x : i.PlaceRatios ιF) : (X →₀ Y) →ₗ[ℤ] Additive B :=
  lsum ℤ fun w => (cocharacterEvalAt (x.val w b)).toIntLinearMap

theorem divisorEval_single (b : X) (x : i.PlaceRatios ιF) (w : X) (y : Y) :
    (divisorEval b x (single w y)).toMul = cocharacterEval y (x.val w b) := by
  rw [divisorEval, lsum_single]
  rfl

theorem divisorEval_sum {J : Type*} (b : X) (x : i.PlaceRatios ιF) (s : Finset J)
    (f : J → X →₀ Y) : (divisorEval b x (∑ j ∈ s, f j)).toMul =
      ∏ j ∈ s, (divisorEval b x (f j)).toMul := by
  rw [map_sum, _root_.toMul_sum]

theorem divisorEval_mul (b : X) (x z : i.PlaceRatios ιF) (f : X →₀ Y) :
    (divisorEval b (x * z) f).toMul = (divisorEval b x f).toMul * (divisorEval b z f).toMul := by
  have he : ∑ w ∈ f.support, single w (f w) = f := f.sum_single
  rw [← he, divisorEval_sum, divisorEval_sum, divisorEval_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [divisorEval_single, divisorEval_single, divisorEval_single]
  exact cocharacterEval_mul _ _ _

theorem divisorEval_change (b c : X) (x : i.PlaceRatios ιF) (f : X →₀ Y) :
    (divisorEval b x f).toMul * cocharacterEval (CocharacterData.degree f) (x.val b c) =
      (divisorEval c x f).toMul := by
  have he : ∑ w ∈ f.support, single w (f w) = f := f.sum_single
  rw [← he, divisorEval_sum, divisorEval_sum, map_sum, cocharacterEval_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [CocharacterData.degree_single, divisorEval_single, divisorEval_single, ← cocharacterEval_mul, x.ratio]

theorem divisorEval_eq (b c : X) (x : i.PlaceRatios ιF) {f : X →₀ Y} (hf : CocharacterData.degree f = 0) :
    (divisorEval b x f).toMul = (divisorEval c x f).toMul := by
  simpa only [hf, cocharacterEval_zero, mul_one] using divisorEval_change b c x f

/-- The pairing as a homomorphism in its ratio argument. -/
def evalRatios (b : X) (f : X →₀ Y) : i.PlaceRatios ιF →* B where
  toFun x := (divisorEval b x f).toMul
  map_mul' x z := divisorEval_mul b x z f
  map_one' := by
    have h := divisorEval_mul b 1 1 f
    rw [one_mul] at h
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))

variable (q : S ⟶ T)
local notation "C" => torusCoefficients (AlgebraicClosure F) q

theorem divisorEval_translate (σ : Γ) (b : X) (x : i.PlaceRatios ιF) (f : X →₀ Y) :
    (divisorEval (σ • b) (σ • x) ((C).translate σ f)).toMul = σ • (divisorEval b x f).toMul := by
  have he : ∑ w ∈ f.support, single w (f w) = f := f.sum_single
  rw [← he, map_sum, divisorEval_sum, divisorEval_sum, Finset.smul_prod']
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [translate_single, divisorEval_single, divisorEval_single, smul_cocharacterEval,
    PlaceRatios.smul_val]
  change cocharacterEval _ (σ • x.val (σ⁻¹ • σ • w) (σ⁻¹ • σ • b)) = _
  rw [inv_smul_smul, inv_smul_smul]
  rfl

/-- The translates of a norm-zero divisor as a degree minus one cycle in
the pairing with ratios. -/
def divisorPairing (hs : i.Splits C) (b : X) (f : X →₀ Y) (hf : CocharacterData.degree f = 0)
    (hn : divisorNorm ιF i C f = 0) : CupPairing i.quotient (i.PlaceRatios ιF) B where
  pair r := evalRatios b ((C).translate (Quotient.out r) f)
  equivariant σ r x := by
    rw [hs.translate_out]
    refine (divisorEval_eq b (σ • b) (σ • x) ?_).trans
      (divisorEval_translate q σ b x ((C).translate (Quotient.out r) f))
    rw [degree_translate, degree_translate, hf, map_zero, map_zero]
  norm x := by
    rw [divisorNorm_apply] at hn
    exact (divisorEval_sum b x Finset.univ (fun r : i.level.Quot =>
      (C).translate (Quotient.out r) f)).symm.trans (by rw [hn, map_zero]; rfl)

end Langlands.Endoscopy.Rigid.Global.Index
