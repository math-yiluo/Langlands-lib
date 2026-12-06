import Langlands.Shimura.Unitary.HarrisWittParabolic

/-! # Hermitian forms on the compact blocks of the Harris parabolic -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

private theorem harrisMatrixAt_signature {n : ℕ} {I : Type*} [DecidableEq I] {d : I}
    (g : HarrisRealGroup n I d) (i : I) :
    let M := (harrisMatrixAt i g : Matrix (Fin n) (Fin n) ℂ)
    let J := harrisSignature (n := n) (d := d) i
    star M * J * M = (g.val.2.val : ℝ) • J := by
  let u := harrisMatrixAt i g
  let J := harrisSignature (n := n) (d := d) i
  let ν : ℝ := g.val.2.val
  let adj := J * star (u : Matrix (Fin n) (Fin n) ℂ) * J
  have h := congrFun
    (((harrisArchimedeanInvolution n I d).mem_similitudes_iff g.val).mp g.property) i
  rw [Algebra.algebraMap_eq_smul_one, Pi.mul_apply, harrisArchimedeanInvolution_apply_apply] at h
  have he : (u : Matrix (Fin n) (Fin n) ℂ) * adj = ν • 1 := by
    simpa only [u, adj, J, ν, Pi.smul_apply, Pi.one_apply, harrisMatrixAt_coe] using h
  have hadj : adj = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (ν • 1) := by
    rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hmul : adj * (u : Matrix (Fin n) (Fin n) ℂ) = ν • 1 := by
    rw [hadj, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul]
  have hh := congrArg (fun z : Matrix (Fin n) (Fin n) ℂ => J * z) hmul
  simpa only [adj, ← mul_assoc, J, harrisSignature_sq, one_mul, mul_smul_comm, mul_one] using hh

section Witt

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "Mid" => Middle a b
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "G" => HarrisRealGroup (r + 2) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d) (Nat.succ_pos r)
local notation "w" => wittBasis hab

private theorem pairing_similitude (g : G) (x y : Fin (r + 2) → ℂ) :
    harrisColumnPairing ((harrisMatrixAt d g : Mat) *ᵥ x) ((harrisMatrixAt d g : Mat) *ᵥ y) =
      (g.val.2.val : ℝ) • harrisColumnPairing x y := by
  have h := harrisMatrixAt_signature g d
  simp only [harrisSignature, ite_true, show r + 2 - 1 = r + 1 by omega] at h
  unfold harrisColumnPairing
  simp only [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, h]
  rw [← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.dotProduct_mulVec]

private theorem wittParabolic_mulVec (p : P) (x : Fin (r + 2) → ℂ) :
    (harrisMatrixAt d (p : G) : Mat) *ᵥ w x = w (harrisWittParabolicMatrix p *ᵥ x) := by
  let Y := harrisWittParabolicMatrix p
  have hY : wittConjugation hab Y = (harrisMatrixAt d (p : G) : Mat) :=
    (wittConjugation hab).apply_symm_apply _
  rw [← hY]
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' Y))) (w x) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]
  rfl

private theorem pairing_on_hyperplane (x y : Fin (r + 2) → ℂ) (hx : x b = 0) (hy : y b = 0) :
    harrisColumnPairing (w x) (w y) = ∑ k : Mid, star (x k) * y k := by
  classical
  let mid : Fin (r + 2) → Prop := fun k => k ≠ a ∧ k ≠ b
  let f : Fin (r + 2) → ℂ := fun k => star (w x k) * ((if k = b then -1 else 1) * w y k)
  rw [harrisColumnPairing, ← signatureAt_last_eq_harrisSignature r, signatureAt]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
  change ∑ k, f k = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ mid f,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hend : Finset.univ.filter (fun k => ¬ mid k) = {a, b} := by
    ext k
    by_cases hk : k = a <;> simp [mid, hk]
  rw [hend, Finset.sum_pair hab]
  have hcancel : f a + f b = 0 := by
    simp [f, wittBasis, hab, Ne.symm hab, hx, hy]
  rw [hcancel, add_zero]
  exact Finset.sum_congr rfl fun k _ => by
    simp [f, wittBasis, k.property.1, k.property.2]

/-- The form induced on the isotropic hyperplane modulo the line is positive definite
and scales by the multiplier under the middle block. -/
theorem harrisParabolicMiddleBlock_signature (p : P) :
    let M := (harrisParabolicMiddleBlock p : Matrix Mid Mid ℂ)
    Mᴴ * M = (p.val.val.2.val : ℝ) • 1 := by
  let Y := harrisWittParabolicMatrix p
  let e (i : Mid) : Fin (r + 2) → ℂ := Pi.single i.val 1
  have he (i : Mid) : e i b = 0 := Pi.single_eq_of_ne i.property.2.symm 1
  have hcol (i : Mid) : Y *ᵥ e i = Y.col i := Matrix.mulVec_single_one _ _
  have hY (i : Mid) : (Y *ᵥ e i) b = 0 := by
    rw [hcol, Matrix.col_apply]
    exact (harrisWittParabolicMatrix_preserves_flag p).2 _ i.property.2
  ext i j
  have h := pairing_similitude (p : G) (w (e i)) (w (e j))
  rw [wittParabolic_mulVec, wittParabolic_mulVec,
    pairing_on_hyperplane _ _ (hY i) (hY j), pairing_on_hyperplane _ _ (he i) (he j),
    hcol, hcol] at h
  have hcoord (i k : Mid) : e i k = if k = i then 1 else 0 := by
    simp [e, Pi.single_apply, Subtype.ext_iff]
  simp only [harrisParabolicMiddleBlock_val, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  change (∑ k : Mid, star (Y k i) * Y k j) =
    (p.val.val.2.val : ℝ) • (if i = j then 1 else 0)
  simp only [Matrix.col_apply] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [hcoord]
  · congr 1
    rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hcoord, hij]
    · simp [hcoord, hki]

/-- The matrices at the nondistinguished places scale the standard positive definite
Hermitian form by the multiplier. -/
theorem harrisParabolicOtherBlock_signature (p : P) {i : I} (hi : i ≠ d) :
    let M := (harrisMatrixAt i (p : G) : Mat)
    Mᴴ * M = (p.val.val.2.val : ℝ) • 1 := by
  have h : harrisSignature (n := r + 2) (d := d) i = 1 := by
    simp [harrisSignature, hi, signatureMatrix, Matrix.diagonal_one]
  simpa only [h, mul_one, Matrix.star_eq_conjTranspose] using harrisMatrixAt_signature (p : G) i

/-- The middle block and all nondistinguished blocks are similitudes of the standard
Hermitian pairing with the same multiplier. -/
def HarrisParabolicLeviFormStatement (p : P) : Prop :=
  (let M := (harrisParabolicMiddleBlock p : Matrix Mid Mid ℂ)
   Mᴴ * M = (p.val.val.2.val : ℝ) • 1) ∧
  ∀ i : I, i ≠ d →
    let M := (harrisMatrixAt i (p : G) : Mat)
    Mᴴ * M = (p.val.val.2.val : ℝ) • 1

theorem harrisParabolicLeviFormStatement (p : P) : HarrisParabolicLeviFormStatement p :=
  ⟨harrisParabolicMiddleBlock_signature p, fun _ hi => harrisParabolicOtherBlock_signature p hi⟩

end Witt

end Langlands.Shimura
