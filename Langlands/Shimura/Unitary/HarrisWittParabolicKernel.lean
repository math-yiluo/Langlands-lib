import Langlands.Shimura.Unitary.HarrisWittParabolic

/-! # The unipotent kernel in Harris Witt coordinates -/

noncomputable section

open Matrix
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mid" => Middle a b
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "J" => signatureMatrix (r + 2) (r + 1)
local notation "G" => HarrisRealGroup (r + 2) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d) hr
local notation "w" => wittBasis hab

private theorem wittParabolic_mulVec (p : P) (x : Fin (r + 2) → ℂ) :
    (harrisMatrixAt d (p : G) : Mat) *ᵥ w x = w (harrisWittParabolicMatrix p *ᵥ x) := by
  let T := harrisWittParabolicMatrix p
  have hT : wittConjugation hab T = (harrisMatrixAt d (p : G) : Mat) :=
    (wittConjugation hab).apply_symm_apply _
  rw [← hT]
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' T))) (w x) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]
  rfl

private theorem wittBasis_line : w (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [wittBasis, Ne.symm hab]
  · have hb : (j.castSucc : Fin (r + 2)) ≠ b := Fin.castSucc_ne_last j
    by_cases hj : j = 0
    · subst j
      simp [wittBasis, harrisIsotropicColumn]
    · have ha : (j.castSucc : Fin (r + 2)) ≠ a :=
        fun h => hj (Fin.ext (congrArg (fun i : Fin (r + 2) => i.val) h))
      simp [wittBasis, harrisIsotropicColumn, ha, hb, hj]

private theorem wittColumn_line (p : P) :
    harrisWittParabolicMatrix p *ᵥ Pi.single a 1 =
      (harrisIsotropicLineCharacter hr p : ℂ) • Pi.single a 1 := by
  apply (wittBasis hab).injective
  rw [← wittParabolic_mulVec, map_smul, wittBasis_line]
  exact harrisIsotropicLineCharacter_smul hr p

/-- The first diagonal entry in the Witt basis is the isotropic-line scalar. -/
theorem harrisWittParabolicMatrix_firstDiagonal (p : P) :
    harrisWittParabolicMatrix p a a = (harrisIsotropicLineCharacter hr p : ℂ) := by
  have h := wittColumn_line p
  rw [Matrix.mulVec_single_one] at h
  simpa only [Matrix.col_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    using congrFun h a

private theorem pairing_similitude (g : G) (x y : Fin (r + 2) → ℂ) :
    harrisColumnPairing ((harrisMatrixAt d g : Mat) *ᵥ x) ((harrisMatrixAt d g : Mat) *ᵥ y) =
      (g.val.2.val : ℝ) • harrisColumnPairing x y := by
  let u := harrisMatrixAt d g
  let ν : ℝ := g.val.2.val
  let adj := J * star (u : Mat) * J
  have h := congrFun
    (((harrisArchimedeanInvolution (r + 2) I d).mem_similitudes_iff g.val).mp g.property) d
  rw [Algebra.algebraMap_eq_smul_one, Pi.mul_apply, harrisArchimedeanInvolution_apply_apply] at h
  have he : (u : Mat) * adj = ν • 1 := by
    simpa only [u, adj, ν, harrisSignature, ite_true, show r + 2 - 1 = r + 1 by omega,
      Pi.smul_apply, Pi.one_apply, harrisMatrixAt_coe] using h
  have hadj : adj = (↑u⁻¹ : Mat) * (ν • (1 : Mat)) := by
    rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hmul : adj * (u : Mat) = ν • 1 := by
    rw [hadj, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul]
  have hsig : star (u : Mat) * J * (u : Mat) = ν • J := by
    simpa only [adj, ← mul_assoc, signatureMatrix_sq, one_mul, mul_smul_comm, mul_one] using
      congrArg (fun A : Mat => J * A) hmul
  unfold harrisColumnPairing
  simp only [← show (u : Mat) = harrisMatrixAt d g from rfl, Matrix.star_mulVec,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, hsig]
  rw [← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.dotProduct_mulVec]

private theorem pairing_witt_line (x : Fin (r + 2) → ℂ) :
    harrisColumnPairing (w (Pi.single a (1 : ℂ))) (w x) = 2 * x b := by
  have hv : w (Pi.single a (1 : ℂ)) = Pi.single a 1 + Pi.single b 1 := by
    funext i
    by_cases ha : i = a
    · subst i
      simp [wittBasis, hab]
    · by_cases hb : i = b
      · subst i
        simp [wittBasis, Ne.symm hab]
      · simp [wittBasis, ha, hb]
  rw [hv, harrisColumnPairing, ← signatureAt_last_eq_harrisSignature r, signatureAt]
  simp only [star_add, Pi.star_single, star_one, add_dotProduct, single_dotProduct, one_mul,
    Matrix.mulVec_diagonal]
  simp [wittBasis, hab, Ne.symm hab]
  ring

/-- The endpoint entries of a Witt parabolic matrix pair to the real multiplier. -/
theorem harrisWittParabolicMatrix_lastDiagonal (p : P) :
    star (harrisIsotropicLineCharacter hr p : ℂ) * harrisWittParabolicMatrix p b b =
      (p.val.val.2.val : ℂ) := by
  let x : Fin (r + 2) → ℂ := Pi.single a 1
  let y : Fin (r + 2) → ℂ := Pi.single b 1
  let α : ℂ := harrisIsotropicLineCharacter hr p
  have hscale (v z : Fin (r + 2) → ℂ) :
      harrisColumnPairing (α • v) z = star α * harrisColumnPairing v z := by
    rw [harrisColumnPairing, star_smul, smul_dotProduct, ← harrisColumnPairing, smul_eq_mul]
  have h := pairing_similitude (p : G) (w x) (w y)
  rw [wittParabolic_mulVec, wittParabolic_mulVec, show
    harrisWittParabolicMatrix p *ᵥ x = α • x from wittColumn_line p, map_smul, hscale,
    pairing_witt_line, pairing_witt_line, show y b = 1 from Pi.single_eq_same b 1,
    show harrisWittParabolicMatrix p *ᵥ y = (harrisWittParabolicMatrix p).col b from
      Matrix.mulVec_single_one _ _, Matrix.col_apply, mul_one, Complex.real_smul] at h
  linear_combination h / 2

/-- A line stabilizer with trivial diagonal data differs from the identity by
a matrix in the positive Witt grading. -/
def HarrisWittParabolicKernelStatement (p : P) : Prop :=
  harrisIsotropicLineCharacter hr p = 1 →
  p.val.val.2 = 1 →
  harrisParabolicMiddleBlock p = 1 →
  harrisWittParabolicMatrix p - 1 ∈ positive a b

theorem harrisWittParabolicKernelStatement (p : P) : HarrisWittParabolicKernelStatement p := by
  intro hline hν hmid
  have hd₁ : harrisWittParabolicMatrix p a a = 1 := by
    rw [harrisWittParabolicMatrix_firstDiagonal, hline, Units.val_one]
  have hd₂ : harrisWittParabolicMatrix p b b = 1 := by
    simpa only [hline, hν, Units.val_one, star_one, one_mul, Complex.ofReal_one] using
      harrisWittParabolicMatrix_lastDiagonal p
  obtain ⟨hcol, hrow⟩ := harrisWittParabolicMatrix_preserves_flag p
  apply mem_positive.mpr
  intro i j hij
  rw [Matrix.sub_apply, sub_eq_zero]
  by_cases hi : i = a
  · have hj : j = a := by
      by_contra hn
      have h := @weight_le_zero (Fin (r + 2)) _ a b j hn
      rw [hi, weight_left] at hij
      omega
    rw [hi, hj, hd₁, Matrix.one_apply_eq]
  by_cases hj : j = b
  · have hi' : i = b := by
      by_contra hn
      have h := @zero_le_weight (Fin (r + 2)) _ a b i hn
      rw [hj, weight_right hab] at hij
      omega
    rw [hi', hj, hd₂, Matrix.one_apply_eq]
  by_cases hja : j = a
  · rw [hja, hcol i hi, Matrix.one_apply_ne hi]
  by_cases hib : i = b
  · rw [hib, hrow j hj, Matrix.one_apply_ne (Ne.symm hj)]
  let i' : Mid := ⟨i, hi, hib⟩
  let j' : Mid := ⟨j, hja, hj⟩
  have h := congrArg (fun U : (Matrix Mid Mid ℂ)ˣ => (U : Matrix Mid Mid ℂ) i' j') hmid
  simpa [harrisParabolicMiddleBlock_val, Matrix.one_apply, i', j', Subtype.ext_iff] using h

end Langlands.Shimura
