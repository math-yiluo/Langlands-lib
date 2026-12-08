import Langlands.Global.RankinSelberg.ComplexCompactDiracWeight
import Langlands.Global.RankinSelberg.RealCompactDiracBigCell

/-! # Diagonal contraction and phase cancellation on the complex big cell -/

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open ComplexGramFormula (phaseUnit phaseUnit_val ofReal_cpow_two_mul)
open ComplexPrincipalSeriesExtension (extension phaseMatrix phaseMatrix_val phaseUnit_mul)
open LowerUnipotentRestriction
open RealCompactDirac (lowerConstant one_le_lowerConstant scaleFactor tail)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "G" => Langlands.GeneralLinear n ℂ

private theorem corner_diagonal (a : Fin n → ℂ) (l : ℕ) :
    corner (Matrix.diagonal a) l = ∏ i ∈ tail n l, a i := by
  have hd : (Matrix.diagonal a).IsUpperTriangular := Matrix.blockTriangular_diagonal _
  simpa only [mul_one, Matrix.diagonal_apply_eq, corner_one] using
    corner_upper_mul hd (1 : Mat) l

private theorem angularPolynomial_diagonal (ds : List ComplexCharacterData) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    ∃ c : ℝ, 0 ≤ c ∧ angularPolynomial ds (Matrix.diagonal fun i => (r i : ℂ)) = (c : ℂ) := by
  let R (l : ℕ) : ℝ := ∏ i ∈ tail n l, r i
  have hR (l : ℕ) : 0 ≤ R l := Finset.prod_nonneg fun i _ => hr i
  refine ⟨∏ l : Fin n, R l ^ (nzWeight ds l).toNat * R l ^ (-nzWeight ds l).toNat,
    Finset.prod_nonneg fun l _ => mul_nonneg (pow_nonneg (hR l) _) (pow_nonneg (hR l) _), ?_⟩
  have hc (l : ℕ) : corner (Matrix.diagonal fun i => (r i : ℂ)) l = (R l : ℂ) := by
    rw [corner_diagonal, Complex.ofReal_prod]
  simp only [angularPolynomial, hc, Complex.conj_ofReal, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- On the upper–lower cell the phase of the angular polynomial comes from the upper diagonal. -/
theorem angularPolynomial_eq_phase_mul_norm (ds : List ComplexCharacterData) {X b L : Mat}
    (hb : b.IsUpperTriangular) (hL : IsLowerUnipotent L) (hX : X = b * L)
    (a : Fin n → ℂˣ) (ha : ∀ i, (a i : ℂ) = b i i) :
    angularPolynomial ds X = phaseCharacter ds a * (‖angularPolynomial ds X‖ : ℂ) := by
  have hcorner (l : ℕ) :
      corner X l = corner (Matrix.diagonal fun i => (a i : ℂ)) l := by
    simp only [corner_eq_prod hb hL hX, corner_diagonal, ha]
  have hdiag : Matrix.diagonal (fun i => (a i : ℂ)) =
      (phaseMatrix a).val * Matrix.diagonal (fun i => (‖(a i : ℂ)‖ : ℂ)) := by
    rw [phaseMatrix_val, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [phaseUnit_val, div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr (a i).ne_zero)]
  have hang : angularPolynomial ds X = angularPolynomial ds
      (Matrix.diagonal fun i => (a i : ℂ)) := by simp only [angularPolynomial, hcorner]
  obtain ⟨c, hc, hposdiag⟩ :=
    angularPolynomial_diagonal ds (fun i => ‖(a i : ℂ)‖) fun i => norm_nonneg _
  rw [hang, hdiag, phaseMatrix_val, angularPolynomial_diagonal_mul, ← phaseMatrix_val,
    angularPolynomial_phaseMatrix, hposdiag, norm_mul, norm_phaseCharacter, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

/-- The positive diagonal units with entries `max(t, 1)^(n - 1 - i)`. -/
def scaleUnits (n : ℕ) (t : ℝ) : Fin n → ℂˣ := fun i =>
  Units.map Complex.ofRealHom.toMonoidHom (RealCompactDirac.scaleUnits n t i)

private theorem scaleUnits_val (t : ℝ) (i : Fin n) :
    (scaleUnits n t i : ℂ) = ((RealCompactDirac.scaleUnits n t i : ℝ) : ℂ) := rfl

private theorem coe_scaleUnits_inv (t : ℝ) (i : Fin n) :
    (((scaleUnits n t i)⁻¹ : ℂˣ) : ℂ) =
      (((RealCompactDirac.scaleUnits n t i : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [scaleUnits, ← map_inv]
  change ((((RealCompactDirac.scaleUnits n t i)⁻¹ : ℝˣ) : ℝ) : ℂ) = _
  rw [Units.val_inv_eq_inv_val]

private theorem phaseUnit_scaleUnits_inv (t : ℝ) (i : Fin n) :
    phaseUnit ((scaleUnits n t i)⁻¹) = 1 := by
  have hp := inv_pos.2 (RealCompactDirac.scaleUnits_pos t i)
  apply Units.ext
  rw [phaseUnit_val, coe_scaleUnits_inv, Units.val_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_self (by exact_mod_cast hp.ne')]

private theorem dualCharacter_eq (ds : List ComplexCharacterData) (a : Fin n → ℂˣ) :
    principalSeriesCharacter ℂ n (dualPositionCharacter ds) a =
      (∏ i : Fin n, (‖(a i : ℂ)‖ : ℂ) ^ (2 * dualExponent n ds i)) *
        (phaseCharacter ds a)⁻¹ := by
  have hf (l : ℕ) (z : ℂˣ) : dualPositionCharacter ds l z =
      dualPositionCharacter ds l (phaseUnit z) *
        ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (-ComplexGramFormula.complexPositionExponent ds l) := by
    rw [dualPositionCharacter, ComplexGramFormula.complexPositionCharacter_eq_phaseUnit_mul,
      mul_inv, Complex.cpow_neg, dualPositionCharacter]
  rw [ComplexGramFormula.principalSeriesCharacter_eq _ hf]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact (ofReal_cpow_two_mul (norm_pos_iff.mpr (a i).ne_zero) (dualExponent n ds i)).symm
  · simp [principalSeriesCharacter, phaseCharacter, dualPositionCharacter,
      ComplexGramFormula.norm_phaseUnit, Finset.prod_inv_distrib]

private theorem norm_le_of_entries_le {X : Mat} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖X i j‖ ≤ c) : ‖X‖ ≤ n * c := by
  let c' : NNReal := ⟨c, hc⟩
  have hsum : (Finset.univ.sup fun i => ∑ j, ‖X i j‖₊) ≤ (n : NNReal) * c' := by
    refine Finset.sup_le fun i _ => ?_
    calc
      ∑ j, ‖X i j‖₊ ≤ ∑ _j : Fin n, c' := Finset.sum_le_sum fun j _ => h i j
      _ = (n : NNReal) * c' := by simp
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast hsum

/-- Diagonal scaling contracts the lower factor and separates the translated dual extension. -/
theorem bigCell_decomposition (ds : List ComplexCharacterData) (m : ℕ) {ψ : U → ℂ}
    (hψ : IsInversePhaseCovariant ds ψ) (k : U) (hQ : 0 < cornerProduct k.val)
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ Y : G, IsLowerUnipotent (Y : Mat) ∧
      ‖(Y : Mat) - 1‖ ≤ t⁻¹ * (n * (lowerConstant n / cornerProduct k.val)) ∧
      seedProfile ds m k *
          extension (dualExponent n ds) ψ
            (Unitary.toUnits k * (Iwasawa.diagonalUnits (scaleUnits n t) : G)⁻¹) =
        scaleFactor (fun i => 2 * dualExponent n ds i) t *
          weight ds m (fun i => 2 * dualExponent n ds i) k *
          extension (dualExponent n ds) ψ Y := by
  have hcorner (l : ℕ) : corner k.val l ≠ 0 :=
    norm_pos_iff.mp (hQ.trans_le (cornerProduct_le_corner k l))
  obtain ⟨b, L, hb, hL, hX⟩ := exists_upper_mul_lower_of_cornerNonzero n k.val
    (cornerNonzero_of_corner_ne_zero fun i _ => hcorner i)
  have hβ (i : Fin n) : corner k.val i = b i i * corner k.val ((i : ℕ) + 1) :=
    corner_eq_mul_succ hb hL hX i
  have hbne (i : Fin n) : b i i ≠ 0 := fun h => hcorner i (by rw [hβ i, h, zero_mul])
  have hratio (i : Fin n) : ‖b i i‖ = cornerRatio k.val i := by
    rw [cornerRatio, hβ i, mul_div_cancel_right₀ _ (hcorner _)]
  let τ (i : Fin n) : ℝ := RealCompactDirac.scaleUnits n t i
  have hτ (i : Fin n) : 0 < τ i := RealCompactDirac.scaleUnits_pos t i
  let A : G := Iwasawa.diagonalUnits (scaleUnits n t)
  have hAval : (A : Mat) = Matrix.diagonal (fun i => (τ i : ℂ)) := by
    rw [Iwasawa.diagonalUnits_val]
    exact congrArg Matrix.diagonal (funext (scaleUnits_val t))
  have hAinv : ((A⁻¹ : G) : Mat) = Matrix.diagonal (fun i => (((τ i)⁻¹ : ℝ) : ℂ)) := by
    change (↑((Iwasawa.diagonalUnits (scaleUnits n t) : G)⁻¹) : Mat) = _
    rw [← map_inv, Iwasawa.diagonalUnits_val]
    exact congrArg Matrix.diagonal (funext (coe_scaleUnits_inv t))
  have hLu : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, det_eq_one_of_isLowerUnipotent hL]
    exact isUnit_one
  let Y : G := A * hLu.unit * A⁻¹
  have hYval : (Y : Mat) = (A : Mat) * L * ((A⁻¹ : G) : Mat) := by
    simp only [Y, Units.val_mul, IsUnit.unit_spec]
  have hYent (i j : Fin n) :
      (Y : Mat) i j = (τ i : ℂ) * L i j * (((τ j)⁻¹ : ℝ) : ℂ) := by
    rw [hYval, hAval, hAinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hYlow : IsLowerUnipotent (Y : Mat) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hYent, hL.1 i j hij, mul_zero, zero_mul]
    · rw [hYent, hL.2 i, mul_one, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (hτ i).ne', Complex.ofReal_one]
  refine ⟨Y, hYlow, ?_, ?_⟩
  · have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hC : 0 ≤ lowerConstant n := zero_le_one.trans (one_le_lowerConstant n)
    have hbound : 0 ≤ t⁻¹ * (lowerConstant n / cornerProduct k.val) := by positivity
    rw [← mul_left_comm (n : ℝ)]
    refine norm_le_of_entries_le hbound fun i j => ?_
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hji.ne', sub_zero, hYent]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hτ i),
        abs_of_pos (inv_pos.2 (hτ j))]
      have hentry : ‖L i j‖ ≤ lowerConstant n / cornerProduct k.val := by
        apply (le_div_iff₀ hQ).2
        exact (mul_le_mul_of_nonneg_left (cornerProduct_le_corner k i) (norm_nonneg _)).trans
          (norm_lower_entry_mul_corner_le k hb hL hX i j)
      calc
        τ i * ‖L i j‖ * (τ j)⁻¹ = (τ i * (τ j)⁻¹) * ‖L i j‖ := by ring
        _ ≤ t⁻¹ * ‖L i j‖ :=
          mul_le_mul_of_nonneg_right (RealCompactDirac.scaleUnits_div_le ht hji) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hentry (inv_nonneg.2 ht0.le)
    · simpa only [Matrix.sub_apply, Matrix.one_apply_eq, hYlow.2, sub_self, norm_zero] using hbound
    · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, hYlow.1 i j hij, sub_zero, norm_zero]
        using hbound
  · let a (i : Fin n) : ℂˣ := Units.mk0 (b i i) (hbne i)
    let d (i : Fin n) : ℂˣ := a i * (scaleUnits n t i)⁻¹
    let B : Mat := b * ((A⁻¹ : G) : Mat)
    have hBup : B.IsUpperTriangular := by
      unfold B
      rw [hAinv]
      exact hb.mul (Matrix.blockTriangular_diagonal _)
    have hd (i : Fin n) : (d i : ℂ) = b i i * (((τ i)⁻¹ : ℝ) : ℂ) := by
      simp only [d, a, τ, Units.val_mul, Units.val_mk0, coe_scaleUnits_inv]
    have hBd (i : Fin n) : B i i = (d i : ℂ) := by
      dsimp only [B]
      rw [hAinv, Matrix.mul_diagonal, hd]
    have htrans : ((Unitary.toUnits k * A⁻¹ : G) : Mat) = B * (Y : Mat) := by
      dsimp only [B]
      rw [Units.val_mul, hYval]
      change k.val * ((A⁻¹ : G) : Mat) = _
      rw [hX]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((A⁻¹ : G) : Mat) (A : Mat), ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    let D : G := Iwasawa.diagonalUnits d
    let u₀ : G := D⁻¹ * (Unitary.toUnits k * A⁻¹) * Y⁻¹
    have huval : (u₀ : Mat) = Matrix.diagonal (fun i => ((d i : ℂ)⁻¹)) * B := by
      have hDinv : ((D⁻¹ : G) : Mat) = Matrix.diagonal (fun i => (d i : ℂ)⁻¹) := by
        change (↑((Iwasawa.diagonalUnits d : G)⁻¹) : Mat) = _
        rw [← map_inv, Iwasawa.diagonalUnits_val]
        simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      calc
        (u₀ : Mat) = ((D⁻¹ : G) : Mat) * (B * ((Y * Y⁻¹ : G) : Mat)) := by
          change ((D⁻¹ : G) : Mat) * ((Unitary.toUnits k * A⁻¹ : G) : Mat) *
            ((Y⁻¹ : G) : Mat) = ((D⁻¹ : G) : Mat) * (B * ((Y : Mat) * ((Y⁻¹ : G) : Mat)))
          rw [htrans]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_inv_cancel, Units.val_one, Matrix.mul_one, hDinv]
    have hu : u₀ ∈ upperUnipotent n ℂ := by
      refine ⟨?_, fun i => ?_⟩
      · change (u₀ : Mat).IsUpperTriangular
        rw [huval]
        exact (Matrix.blockTriangular_diagonal _).mul hBup
      · change (u₀ : Mat) i i = 1
        rw [huval, Matrix.diagonal_mul, hBd, inv_mul_cancel₀ (d i).ne_zero]
    have hfac : Unitary.toUnits k * A⁻¹ = D * ((⟨u₀, hu⟩ : upperUnipotent n ℂ) : G) * Y := by
      change Unitary.toUnits k * A⁻¹ = D * u₀ * Y
      simp [u₀, mul_assoc]
    have hphase : phaseCharacter ds d = phaseCharacter ds a := by
      unfold phaseCharacter
      congr 1
      funext i
      simp only [d, phaseUnit_mul, phaseUnit_scaleUnits_inv, mul_one]
    let s (i : Fin n) : ℂ := 2 * dualExponent n ds i
    have hradial : (∏ i : Fin n, (‖(d i : ℂ)‖ : ℂ) ^ s i) =
        scaleFactor s t * ratioProduct s k.val := by
      rw [scaleFactor, ratioProduct, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hτ i)),
        hratio, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (cornerRatio_pos k hQ i).le (inv_pos.2 (hτ i)).le]
      exact mul_comm _ _
    have hphase_ne : phaseCharacter ds a ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_phaseCharacter]; exact zero_lt_one)
    change seedProfile ds m k * extension (dualExponent n ds) ψ (Unitary.toUnits k * A⁻¹) =
      scaleFactor s t * weight ds m s k * extension (dualExponent n ds) ψ Y
    rw [hfac, dualExtension_mul_left hψ, dualCharacter_eq, hphase, hradial, seedProfile,
      angularPolynomial_eq_phase_mul_norm ds hb hL hX a (fun _ => rfl)]
    calc
      _ = (phaseCharacter ds a * (phaseCharacter ds a)⁻¹) *
          (scaleFactor s t * weight ds m s k * extension (dualExponent n ds) ψ Y) := by
        rw [weight, Complex.ofReal_mul]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hphase_ne, one_mul]

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
