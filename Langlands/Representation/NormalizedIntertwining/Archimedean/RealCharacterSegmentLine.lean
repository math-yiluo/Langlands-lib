import Langlands.Representation.NormalizedIntertwining.Archimedean.RealIndividualSegmentReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentCharacterEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve

/-! # Real centered character segments and their diagonal derivatives -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean Langlands.Automorphic
open scoped TensorProduct Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
open private plusCoefficient minusCoefficient from Langlands.Representation.RealReductive.Vogan.BlockRealParabolicCoordinates

variable {n : ℕ}
private theorem standardDiagonalDirection (i : Fin n) :
    translationDiagonalLie (Equiv.refl _) (fun _ => rfl) (Pi.single i 1) =
      realBlockDirection (Matrix.diagonal (Pi.single i 1)) := by
  have hb : blockPairedBasisUnit (Equiv.refl (Fin n)) (fun _ => rfl) = 1 := by
    apply Units.ext
    change blockPairedBasis (1 : Equiv.Perm (Fin n)) = 1
    rw [blockPairedBasis, Matrix.permMatrix_one, ← add_smul,
      show plusCoefficient + minusCoefficient = 1 by unfold plusCoefficient minusCoefficient; ring,
      one_smul]
  apply (glRealPairedLieMatrix (Equiv.refl _) (fun _ => rfl)).injective
  change glRealPairedLieMatrix _ _ ((glRealPairedLieMatrix (Equiv.refl _) (fun _ => rfl)).symm
    (Matrix.diagonal (Pi.single i 1))) = glRealPairedLieMatrix (Equiv.refl _) (fun _ => rfl)
      (realBlockDirection (Matrix.diagonal (Pi.single i 1)))
  rw [LieEquiv.apply_symm_apply, realBlockDirection, glRealPairedLieMatrix_tmul, hb,
    inv_one, Units.val_one, one_mul, mul_one, one_smul]
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases h : j = i <;> simp [h]
  · simp [Matrix.diagonal_apply_ne _ hjk]

private theorem characterDiagonalExp (i : Fin n) (d : RealCharacterData) (t : ℝ) :
    realDetCharacter d (expCurve ℝ (Matrix.diagonal (Pi.single i 1)) t) =
      Complex.exp ((t : ℂ) * d.exponent) := by
  have hdet : (determinant (expCurve ℝ (Matrix.diagonal (Pi.single i 1)) t) : ℝ) = Real.exp t := by
    change Matrix.det (↑(expCurve ℝ (Matrix.diagonal (Pi.single i 1)) t) : Matrix (Fin n) (Fin n) ℝ) = _
    rw [coe_expCurve, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.det_diagonal,
      Finset.prod_eq_single i]
    · simp [Real.exp_eq_exp_ℝ]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [realDetCharacter, d.character_eq, hdet, abs_of_pos (Real.exp_pos t),
    div_self (Real.exp_pos t).ne', Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · simp [Real.pi_pos]
  · simp [Real.pi_pos.le]

private theorem characterLineOfEvaluation (J : Block ℝ n) (d : RealCharacterData)
    (hne : Nontrivial J.KFinite)
    (he : ∀ (v : J.KFinite) g, v.val g = realDetCharacter d g * v.val 1) :
    Nonempty ((realBlockPairModule J).Space ≃ₗ[ℂ] ℂ) ∧
    ∀ i x, (realBlockPairModule J).lieAction
      (translationDiagonalLie (Equiv.refl _) (fun _ => rfl) (Pi.single i 1)) x = d.exponent • x := by
  let E : J.KFinite →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp J.KFinite.subtype
  have hi : Function.Injective E := by
    intro x y hxy
    change x.val 1 = y.val 1 at hxy
    apply Subtype.ext
    funext g
    rw [he x g, he y g, hxy]
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0 : J.KFinite)
    have hv' : E v ≠ 0 := by rw [← map_zero E]; exact hi.ne hv
    refine ⟨LinearEquiv.ofBijective E ⟨hi,fun z => ⟨(z / E v) • v, ?_⟩⟩⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']
  · intro i x
    apply hi
    rw [standardDiagonalDirection, map_smul]
    change (J.gkLie (complexInclusion (glReal n) (realBlockDirection _)) x).val 1 = d.exponent * x.val 1
    rw [realBlockDirection, complexInclusion_tmul, Block.gkLie, kFiniteLie_one_tmul_apply_coe,
      rightDerivative_eq_deriv (J.smooth _ x.property.1)]
    have hx (t : ℝ) : x.val (expCurve ℝ (Matrix.diagonal (Pi.single i 1)) t) =
        Complex.exp ((t : ℂ) * d.exponent) * x.val 1 := by rw [he x, characterDiagonalExp]
    simp only [one_mul, hx]
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const d.exponent).cexp.mul_const (x.val 1)
    simpa using hd.deriv

private theorem realCharacterSegmentLine_aux (k : ℕ) (δ : Block ℝ 1) (d : RealCharacterData)
    (hδ : δ.IsIrreducibleAdmissible) (hp : IsRealLanglandsParameter δ [.character d])
    (hu : IsRealUnitaryDiscreteBlock (.character d)) (J : Block ℝ n) (hn : (k+1)*1 = n)
    (hJ : IsSegmentQuotient J δ k Nat.one_pos hn (-(k : ℝ)/2)) :
    Nonempty ((realBlockPairModule J).Space ≃ₗ[ℂ] ℂ) ∧
    ∀ i x, (realBlockPairModule J).lieAction
      (translationDiagonalLie (Equiv.refl _) (fun _ => rfl) (Pi.single i 1)) x = d.exponent • x := by
  subst n
  exact characterLineOfEvaluation J d hJ.1.1.1
    (centeredSegmentCharacterEvaluation.1 k δ d J hδ hp hu hJ)

theorem realCharacterSegmentLine : RealCharacterSegmentLine := by
  intro k δ J d hδ hp hu hJ
  exact realCharacterSegmentLine_aux k δ d hδ hp hu J (Nat.mul_one _) hJ

/-- The point theorem follows from the line realizations for the rank-two discrete series segments. -/
def RealDiscreteSegmentLinesReduction : Prop :=
  RealDiscreteSegmentLines → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realDiscreteSegmentLinesReduction : RealDiscreteSegmentLinesReduction :=
  realIndividualSegmentReduction realCharacterSegmentLine

#check RealDiscreteSegmentLinesReduction

end Langlands.NormalizedIntertwining.Archimedean
