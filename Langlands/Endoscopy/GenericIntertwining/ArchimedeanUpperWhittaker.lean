import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMovePositions
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLPositions

/-! # The signed longest lift and upper Whittaker coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks SmoothModel
  Langlands.HarmonicAnalysis
open Langlands.NormalizedIntertwining (titsExponent)
open Langlands.NormalizedIntertwining.Archimedean (titsLift)

variable {n : ℕ} {K : Type} [RCLike K]

/-- Longest representative for a complete linear flag, with the Tits signs. -/
def longLift (n : ℕ) (K : Type) [RCLike K] : GeneralLinear n K :=
  titsLift K Fin.revPerm

theorem long_exponent (i : Fin n) : titsExponent Fin.revPerm i = i.rev.val := by
  rw [← Fin.card_Iio]
  apply Finset.card_equiv Fin.revPerm
  intro k
  change _ ↔ k.rev ∈ _
  simp [show ∀ j : Fin n, Fin.revPerm j = j.rev from fun _ => rfl, Fin.rev_lt_rev]

theorem long_entry {X Y : GeneralLinear n K} (h : Y = longLift n K * X * (longLift n K)⁻¹)
    (i j : Fin n) :
    Y.val i.rev j.rev * (linearSigns K Fin.revPerm j : K) =
      (linearSigns K Fin.revPerm i : K) * X.val i j := by
  have he : Y * longLift n K = longLift n K * X := by rw [h,inv_mul_cancel_right]
  rw [longLift,linearTits_eq] at he
  have e := congrArg (fun A : GeneralLinear n K => A.val (Fin.revPerm i) j) he
  simp only [Units.val_mul, Matrix.mul_apply, monomial_apply, Fin.revPerm.injective.eq_iff,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at e
  exact e

theorem long_step {X Y : GeneralLinear n K} (h : Y = longLift n K * X * (longLift n K)⁻¹)
    {i j : Fin n} (hij : i.val + 1 = j.val) : Y.val j.rev i.rev = -X.val j i := by
  have e : linearSigns K Fin.revPerm i = -linearSigns K Fin.revPerm j := by
    have hr : i.rev.val = j.rev.val + 1 := by simp only [Fin.val_rev]; omega
    rw [linearSigns,linearSigns,long_exponent,long_exponent,hr,pow_succ,mul_neg_one]
  apply mul_right_cancel₀ (linearSigns K Fin.revPerm i).ne_zero
  rw [long_entry h,e,Units.val_neg,neg_mul_neg,mul_comm]

namespace FlagPair

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)

include hU in
theorem long_transports : Transports P.pair.oppositePair.nilradicalSubgroup
    P.pair.nilradicalSubgroup (longLift n K) := by
  intro X
  rw [P.complete_unipotent,P.lower_unipotent,hU]
  simp only [MonoidHom.id_apply]
  let Y := longLift n K * X * (longLift n K)⁻¹
  have h : Y = longLift n K * X * (longLift n K)⁻¹ := rfl
  have hz (i j : Fin n) : Y.val i.rev j.rev = 0 ↔ X.val i j = 0 := by
    simpa only [mul_eq_zero,Units.ne_zero,or_false,false_or] using
      Iff.of_eq (congrArg (· = (0 : K)) (long_entry h i j))
  have hd (i : Fin n) : Y.val i.rev i.rev = 1 ↔ X.val i i = 1 := by
    rw [← mul_left_inj' (linearSigns K Fin.revPerm i).ne_zero,long_entry h,one_mul,
      mul_eq_left₀ (linearSigns K Fin.revPerm i).ne_zero]
  constructor
  · exact fun ⟨z,d⟩ => ⟨fun i j hij => (hz i j).mp (z _ _ (Fin.rev_lt_rev.mpr hij)),
      fun i => (hd i).mp (d _)⟩
  · rintro ⟨z,d⟩
    constructor
    · intro i j hij
      simpa only [Fin.rev_rev] using (hz i.rev j.rev).mpr (z _ _ (Fin.rev_lt_rev.mpr hij))
    · intro i
      simpa only [Fin.rev_rev] using (hd i.rev).mpr (d _)

/-- Upper character obtained from the signed lower character at the longest lift. -/
def upperCharacter (hU : R.toUnits = MonoidHom.id _) (ψ : UnitaryAdditiveCharacter K) :
    P.pair.nilradicalSubgroup →* ℂˣ :=
  (P.long_transports hU).move (P.lowerCharacter ψ)

private abbrev Adj (n : ℕ) := {ij : Fin n × Fin n // ij.1.val + 1 = ij.2.val}

private def reverseAdj (s : Adj n) : Adj n :=
  ⟨(s.val.2.rev,s.val.1.rev), by
    have := s.property
    simp only [Fin.val_rev]
    omega⟩

private theorem reverseAdj_inv : Function.Involutive (reverseAdj (n := n)) := by
  intro s
  apply Subtype.ext
  simp [reverseAdj]

theorem upperCharacter_apply (hU : R.toUnits = MonoidHom.id _) (ψ : UnitaryAdditiveCharacter K)
    (Y : P.pair.nilradicalSubgroup) :
    (P.upperCharacter hU ψ Y : ℂ) =
      ψ.complex (∑ s : {ij : Fin n × Fin n // ij.1.val + 1 = ij.2.val},
        Y.val.val s.val.1 s.val.2) := by
  rw [upperCharacter,Transports.move_apply]
  let X := (longLift n K)⁻¹ * Y.val * longLift n K
  have h : Y.val = longLift n K * X * (longLift n K)⁻¹ := by simp [X,mul_assoc]
  change ψ.complex (-∑ s : Adj n, (R.toUnits X).val s.val.2 s.val.1) = _
  rw [hU,← Finset.sum_neg_distrib]
  apply congrArg ψ.complex
  exact Fintype.sum_equiv (Function.Involutive.toPerm reverseAdj reverseAdj_inv) _ _
    fun s => (long_step h s.property).symm

end FlagPair

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors

theorem glReal_upperPositions (n : ℕ) (a : ℝˣ) :
    ChamberPositions (glRealComplete n).pair
      ((glRealComplete n).upperCharacter rfl (realScaledCharacter a)) a
      (fun d => longLift n ℝ * (glRealDirections n).representatives 1 d) :=
  ((glRealComplete n).long_transports rfl).move_positions ((glRealDirections n).compact Fin.revPerm)
    (glReal_positions n a)

theorem glComplex_upperPositions (n : ℕ) (a : ℝˣ) :
    ChamberPositions (glComplexComplete n).pair
      ((glComplexComplete n).upperCharacter rfl (complexScaledCharacter (realToComplex a))) a
      (fun d => longLift n ℂ * (glComplexDirections n).representatives 1 d) :=
  ((glComplexComplete n).long_transports rfl).move_positions
    ((glComplexDirections n).compact Fin.revPerm) (glComplex_positions n a)

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
