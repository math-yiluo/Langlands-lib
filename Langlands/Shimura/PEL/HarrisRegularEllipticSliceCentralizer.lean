import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis

/-! # The real slice centralizer of a regular elliptic similitude -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem exists_conj_diagonal_of_commute {U : Matˣ} {d : Fin n → ℂ}
    {X g : Mat} (hU : g * U.val = U.val * Matrix.diagonal d) (hd : Function.Injective d)
    (hX : Commute X g) :
    ∃ w : Fin n → ℂ, X = U.val * Matrix.diagonal w * U⁻¹.val := by
  have hg : g = U.val * Matrix.diagonal d * U⁻¹.val := by
    rw [← hU, mul_assoc, Units.mul_inv, mul_one]
  rw [hg] at hX
  have hoff := (commute_conj_diagonal_iff U X d).mp hX.eq
  let Y := U⁻¹.val * X * U.val
  let w := fun i : Fin n => Y i i
  have hdiag : Matrix.diagonal w = Y := by
    ext i j
    by_cases hij : i = j
    · subst j
      exact Matrix.diagonal_apply_eq w i
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact (hoff i j (fun he => hij (hd he))).symm
  refine ⟨w, ?_⟩
  rw [hdiag]
  simp only [Y, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]

private theorem norm_le_one_of_conj_diagonal_similitude (r : ℕ) {U : Matˣ} {b : Fin n → Bool}
    (hJ : U.valᴴ * signatureMatrix n r * U.val =
      Matrix.diagonal (fun i => if b i then 1 else -1))
    {w : Fin n → ℂ} {ν : ℝ} (hν : |ν| = 1)
    (h : let X := U.val * Matrix.diagonal w * U⁻¹.val
      X * signatureAdjoint n r X = algebraMap ℝ Mat ν) :
    ‖w‖ ≤ 1 := by
  dsimp only at h
  rw [signatureAdjoint_conj_diagonal r U b hJ,
    Langlands.Shimura.conj_diagonal_mul_conj_diagonal, Algebra.algebraMap_eq_smul_one] at h
  have hdiag : Matrix.diagonal (w * star w) = ν • (1 : Mat) := by
    apply (conj_units_inj U⁻¹).mp
    simpa only [inv_inv, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] using h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hw : w i * star (w i) = (ν : ℂ) := by
    have he := congrArg (fun M : Mat => M i i) hdiag
    simpa only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Complex.real_smul, mul_one] using he
  have hwν : Complex.normSq (w i) = ν := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, ← hw, Complex.star_def, mul_comm]
  have hνpos : 0 ≤ ν := hwν ▸ Complex.normSq_nonneg (w i)
  have hw1 : ‖w i‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, hwν, ← abs_of_nonneg hνpos, hν]
  nlinarith [norm_nonneg (w i)]

/-- The norm-one centralizer of a regular elliptic real point is compact. -/
theorem isCompact_sliceCentralizer_of_isRegularElliptic {γ : G}
    (hγ : IsRegularSemisimple D C γ) (he : IsElliptic D C γ) :
    IsCompact (sliceCentralizer D γ : Set G₁) := by
  let r := fun τ : E →+* ℝ => if τ = C.distinguished then n - 1 else n
  let ν : ℝ := (multiplier σ γ : ℝ)
  have hν : ν ≠ 0 := (multiplier σ γ).ne_zero
  have hg : ∀ τ : E →+* ℝ, pointMatrices D C γ τ *
      signatureAdjoint n (r τ) (pointMatrices D C γ τ) =
        algebraMap ℝ Mat ν := fun τ => congrFun (pointMatrices_similitude D C γ) τ
  choose U d b hU _ hJ using fun τ =>
    exists_signature_orthonormal_eigenbasis (r τ)
      (pointMatrices D C γ τ) ν hν (hg τ) (hγ.isSemisimple D C τ) (he τ)
  have hd (τ : E →+* ℝ) : Function.Injective (d τ) := by
    have hroots := hγ τ
    rw [charpoly_roots_eq_of_mul_eq_diagonal _ (U τ) _ (hU τ)] at hroots
    intro i j hij
    exact Multiset.inj_on_of_nodup_map hroots i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  let B : (E →+* ℝ) → ℝ := fun τ => ‖(U τ).val‖ * ‖(U τ)⁻¹.val‖
  have hB (τ : E →+* ℝ) : 0 ≤ B τ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine isCompact_of_isClosed_of_pointMatrices_norm_le D C (isClosed_sliceCentralizer D γ)
    (∑ τ, B τ) fun x hx => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun τ _ => hB τ)).2 fun τ => ?_
  have hcomm : Commute (pointMatrices D C x.val τ) (pointMatrices D C γ τ) :=
    congrFun ((commute_pointMatrices_iff D C).mpr ((mem_sliceCentralizer_iff_commute D).mp hx)).eq τ
  obtain ⟨w, hw⟩ := exists_conj_diagonal_of_commute (hU τ) (hd τ) hcomm
  have hX := congrFun (pointMatrices_similitude D C x.val) τ
  change pointMatrices D C x.val τ * signatureAdjoint n (r τ) (pointMatrices D C x.val τ) =
    algebraMap ℝ Mat (multiplier σ x.val : ℝ) at hX
  rw [hw] at hX
  have hw1 : ‖w‖ ≤ 1 :=
    norm_le_one_of_conj_diagonal_similitude (r τ) (hJ τ) (abs_multiplier_normOne D x) hX
  calc
    ‖pointMatrices D C x.val τ‖ ≤ (‖(U τ).val‖ * ‖w‖) * ‖(U τ)⁻¹.val‖ := by
      rw [hw]
      apply (norm_mul_le _ _).trans
      rw [← Matrix.linfty_opNorm_diagonal w]
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ B τ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hw1 (norm_nonneg (U τ).val)
    _ ≤ ∑ t, B t := Finset.single_le_sum (fun t _ => hB t) (Finset.mem_univ τ)

/-- The total Haar mass used in the real ordinary orbital formula is finite and has
strictly positive real value at each regular elliptic point. -/
def HarrisRegularEllipticSliceCentralizerVolumeStatement : Prop :=
  ∀ γ : G, IsRegularSemisimple D C γ → IsElliptic D C γ →
  ∀ η : Measure (sliceCentralizer D γ), IsHaarMeasure η →
    η Set.univ < ⊤ ∧ 0 < (η Set.univ).toReal

theorem harrisRegularEllipticSliceCentralizerVolume :
    HarrisRegularEllipticSliceCentralizerVolumeStatement D C := by
  intro γ hγ he η hη
  let _ := hη
  let _ : CompactSpace (sliceCentralizer D γ) :=
    isCompact_iff_compactSpace.mp (isCompact_sliceCentralizer_of_isRegularElliptic D C hγ he)
  have hfinite : η Set.univ < ⊤ := isCompact_univ.measure_lt_top
  exact ⟨hfinite, ENNReal.toReal_pos (measure_univ_pos.mpr (NeZero.ne η)).ne' hfinite.ne⟩

end Langlands.Shimura.KottwitzReal
