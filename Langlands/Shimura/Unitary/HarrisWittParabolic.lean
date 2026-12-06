import Langlands.Algebra.RankOneMatrixRootBasis
import Langlands.Shimura.Unitary.HarrisRankOneGeneration
import Langlands.Shimura.Unitary.HarrisRankOneInductionTwist
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The middle block of the Harris isotropic-line stabilizer -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "J" => signatureMatrix (r + 2) (r + 1)
local notation "G" => HarrisRealGroup (r + 2) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d) hr
local notation "M" => (fun g : G => (harrisMatrixAt d g : Mat))
local notation "w" => wittBasis hab

/-- The distinguished block of the line stabilizer, written in the Witt basis. -/
def harrisWittParabolicMatrix : P →* Mat :=
  (wittConjugation hab).symm.toMonoidHom.comp
    ((Units.coeHom Mat).comp ((harrisMatrixAt d).comp (Subgroup.subtype P)))

theorem continuous_harrisWittParabolicMatrix :
    Continuous (harrisWittParabolicMatrix (r := r) (d := d)) :=
  (wittConjugation hab).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp ((continuous_harrisMatrixAt d).comp continuous_subtype_val))

private theorem distinguished_signature (g : G) :
    star (M g) * J * M g = (g.val.2.val : ℝ) • J := by
  let u := harrisMatrixAt d g
  let ν : ℝ := g.val.2.val
  let adj := J * star (u : Mat) * J
  let σ := harrisArchimedeanInvolution (r + 2) I d
  have h := congrFun ((σ.mem_similitudes_iff g.val).mp g.property) d
  dsimp only [σ] at h
  rw [Algebra.algebraMap_eq_smul_one, Pi.mul_apply, harrisArchimedeanInvolution_apply_apply] at h
  have he : (u : Mat) * adj = ν • 1 := by
    simpa only [u, adj, ν, harrisSignature, ite_true, show r + 2 - 1 = r + 1 by omega, Pi.smul_apply,
      Pi.one_apply, harrisMatrixAt_coe] using h
  have hadj : adj = (↑u⁻¹ : Mat) * (ν • (1 : Mat)) := by
    rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hmul : adj * (u : Mat) = ν • 1 := by
    rw [hadj, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul]
  have hh := congrArg (fun z : Mat => J * z) hmul
  simpa only [u, adj, ν, ← mul_assoc, signatureMatrix_sq, one_mul, mul_smul_comm, mul_one] using hh

private theorem pairing_similitude (g : G) (x y : Fin (r + 2) → ℂ) :
    harrisColumnPairing (M g *ᵥ x) (M g *ᵥ y) =
      (g.val.2.val : ℝ) • harrisColumnPairing x y := by
  unfold harrisColumnPairing
  simp only [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
    distinguished_signature]
  rw [← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.dotProduct_mulVec]

private theorem wittBasis_line :
    w (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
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

private theorem wittLine_pairing (x : Fin (r + 2) → ℂ) :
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

private theorem wittParabolic_mulVec (p : P) (x : Fin (r + 2) → ℂ) :
    M (p : G) *ᵥ w x = w (harrisWittParabolicMatrix p *ᵥ x) := by
  let Y := harrisWittParabolicMatrix p
  have hY : wittConjugation hab Y = M (p : G) := (wittConjugation hab).apply_symm_apply _
  rw [← hY]
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' Y))) (w x) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]
  rfl

private theorem wittParabolic_firstColumn_zero (p : P) {i : Fin (r + 2)} (hi : i ≠ a) :
    harrisWittParabolicMatrix p i a = 0 := by
  have h : harrisWittParabolicMatrix p *ᵥ Pi.single a 1 =
      (harrisIsotropicLineCharacter hr p : ℂ) • Pi.single a 1 := by
    apply (wittBasis hab).injective
    rw [← wittParabolic_mulVec, map_smul, wittBasis_line]
    exact harrisIsotropicLineCharacter_smul hr p
  rw [Matrix.mulVec_single_one] at h
  simpa only [Matrix.col_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero] using congrFun h i

private theorem pairing_smul_left (α : ℂ) (x y : Fin (r + 2) → ℂ) :
    harrisColumnPairing (α • x) y = star α * harrisColumnPairing x y := by
  rw [harrisColumnPairing, star_smul, smul_dotProduct, ← harrisColumnPairing, smul_eq_mul]

private theorem wittParabolic_lastRow_zero (p : P) {j : Fin (r + 2)} (hj : j ≠ b) :
    harrisWittParabolicMatrix p b j = 0 := by
  have h := pairing_similitude (p : G) (w (Pi.single a 1)) (w (Pi.single j 1))
  rw [wittParabolic_mulVec p (Pi.single j 1), wittBasis_line,
    harrisIsotropicLineCharacter_smul hr p, ← wittBasis_line, pairing_smul_left,
    wittLine_pairing, wittLine_pairing, Pi.single_eq_of_ne hj.symm, mul_zero,
    smul_zero, Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (star_ne_zero.mpr (Units.ne_zero _)))).resolve_left (by norm_num)

/-- Off the isotropic line the first column vanishes, and off the final
coordinate the bottom row vanishes. This is the flag consisting of the
isotropic line and its perpendicular hyperplane. -/
def HarrisWittParabolicMatrixStatement (p : P) : Prop :=
  (∀ i, i ≠ a → harrisWittParabolicMatrix p i a = 0) ∧
  (∀ j, j ≠ b → harrisWittParabolicMatrix p b j = 0)

theorem harrisWittParabolicMatrix_preserves_flag (p : P) : HarrisWittParabolicMatrixStatement p :=
  ⟨fun _ hi => wittParabolic_firstColumn_zero p hi, fun _ hj => wittParabolic_lastRow_zero p hj⟩

local notation "Mid" => Middle a b
local notation "mid" => fun i : Fin (r + 2) => i ≠ a ∧ i ≠ b

private def harrisMiddleBlockMatrix : P →* Matrix Mid Mid ℂ where
  toFun p := (harrisWittParabolicMatrix p).toBlock mid mid
  map_one' := by rw [map_one, Matrix.toBlock_one_self]
  map_mul' p q := by
    change (harrisWittParabolicMatrix (p * q)).toBlock mid mid =
      (harrisWittParabolicMatrix p).toBlock mid mid * (harrisWittParabolicMatrix q).toBlock mid mid
    rw [map_mul, Matrix.toBlock_mul_eq_add mid mid mid, add_eq_left]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hk : (k : Fin (r + 2)) = a ∨ (k : Fin (r + 2)) = b := by
      simpa only [not_and_or, not_ne_iff] using k.property
    simp only [Matrix.toBlock_apply]
    rcases hk with hk | hk
    · rw [hk, (harrisWittParabolicMatrix_preserves_flag p).1 i i.2.1, zero_mul]
    · rw [hk, (harrisWittParabolicMatrix_preserves_flag q).2 j j.2.2, mul_zero]

/-- The induced action on the orthogonal hyperplane modulo the isotropic line. -/
def harrisParabolicMiddleBlock : P →* (Matrix Mid Mid ℂ)ˣ :=
  (harrisMiddleBlockMatrix (r := r) (d := d)).toHomUnits

theorem harrisParabolicMiddleBlock_val (p : P) :
    (harrisParabolicMiddleBlock p : Matrix Mid Mid ℂ) =
      (harrisWittParabolicMatrix p).submatrix Subtype.val Subtype.val := rfl

theorem continuous_harrisParabolicMiddleBlock :
    Continuous (harrisParabolicMiddleBlock (r := r) (d := d)) := by
  have h : Continuous fun p : P => (harrisParabolicMiddleBlock p : Matrix Mid Mid ℂ) :=
    continuous_harrisWittParabolicMatrix.matrix_submatrix Subtype.val Subtype.val
  have hi : Continuous fun p : P => (harrisParabolicMiddleBlock p⁻¹ : Matrix Mid Mid ℂ) :=
    h.comp continuous_inv
  exact Units.continuous_iff.mpr ⟨h, by simpa only [map_inv] using hi⟩

end Langlands.Shimura
