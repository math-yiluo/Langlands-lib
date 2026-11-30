import Langlands.Global.Factors.RealTwoBlockJacquetRestriction
import Langlands.Global.Factors.ArchimedeanTwoBlockOpenCell
import Langlands.Global.RankinSelberg.RealPrincipalSeriesHeight
import Langlands.Global.RankinSelberg.RealMatrixHeightBounds

/-! # Height and modulus bounds on the real two-block open cell -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula

/-! ## Heights -/

section Height

variable {n : ℕ}

theorem realMatrixHeight_mul_unitary (g : Langlands.GeneralLinear n ℝ) {k : Langlands.GeneralLinear n ℝ}
    (hk : k ∈ unitaryCompact ℝ n) : realMatrixHeight (g * k) = realMatrixHeight g := by
  rw [← RealPlaceRestriction.realMatrixHeight_inv, mul_inv_rev,
    RealPrincipalSeries.realMatrixHeight_unitary_mul ((unitaryCompact ℝ n).inv_mem hk),
    RealPlaceRestriction.realMatrixHeight_inv]

theorem realMatrixHeight_bpart (g : Langlands.GeneralLinear n ℝ) :
    realMatrixHeight (bpart g) = realMatrixHeight g := by
  rw [bpart, realMatrixHeight_mul_unitary _ ((unitaryCompact ℝ n).inv_mem (kpart g).property)]

end Height

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ

theorem sum_sq_sub_le {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → Fin N)
    (he : Function.Injective e) (e' : κ → Fin N) (he' : Function.Injective e')
    (M : Matrix (Fin N) (Fin N) ℝ) :
    ∑ a, ∑ b, ‖M (e a) (e' b)‖ ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  classical
  calc ∑ a, ∑ b, ‖M (e a) (e' b)‖ ^ 2 ≤ ∑ a, ∑ j, ‖M (e a) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_image (f := fun j => ‖M (e a) j‖ ^ 2) (fun x _ y _ h => he' h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg _)
    _ ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun i => ∑ j, ‖M i j‖ ^ 2) (fun x _ y _ h => he h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem realMatrixHeight_le_of_entries {n N : ℕ} (A : Langlands.GeneralLinear n ℝ)
    (M : Langlands.GeneralLinear N ℝ) (e : Fin n → Fin N) (he : Function.Injective e)
    (h1 : ∀ a b, (A : Matrix (Fin n) (Fin n) ℝ) a b = (M : Matrix (Fin N) (Fin N) ℝ) (e a) (e b))
    (h2 : ∀ a b, ((A⁻¹ : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ) a b =
      ((M⁻¹ : Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ) (e a) (e b)) :
    realMatrixHeight A ≤ realMatrixHeight M := by
  unfold realMatrixHeight
  simp only [h1, h2, Finset.sum_add_distrib]
  exact add_le_add (sum_sq_sub_le e he e he _) (sum_sq_sub_le e he e he _)

theorem realMatrixHeight_leviProjection_le (p : (blockShape r t).parabolic ℝ)
    (i : Fin (blockShape r t).length) :
    realMatrixHeight ((blockShape r t).leviProjection ℝ p i) ≤ realMatrixHeight p.val := by
  refine realMatrixHeight_le_of_entries _ _ ((blockShape r t).index i)
    ((blockShape r t).index i).injective (fun a b => rfl) (fun a b => ?_)
  have hinv : ((blockShape r t).leviProjection ℝ p i)⁻¹ = (blockShape r t).leviProjection ℝ p⁻¹ i := by
    rw [map_inv]
    rfl
  rw [hinv]
  rfl

theorem realMatrixHeight_leviOf_le (g : G) (i : Fin (blockShape r t).length) :
    realMatrixHeight (leviOf g i) ≤ realMatrixHeight g := by
  have h := realMatrixHeight_leviProjection_le (r := r) (t := t) ⟨bpart g, bpart_mem_parabolic g⟩ i
  rwa [realMatrixHeight_bpart] at h


/-! ## The open cell -/

open OpenCell in
theorem openCellWeyl_mem_unitaryCompact :
    openCellWeyl ℝ r t ∈ unitaryCompact ℝ (r + t + 2) := by
  rw [mem_unitaryCompact_iff]
  have hw : ((openCellWeyl ℝ r t : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) *
      star ((openCellWeyl ℝ r t : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) = 1 := by
    rw [openCellWeyl_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_zero, Matrix.mul_one,
      zero_add, add_zero]
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  exact mul_eq_one_comm.mp hw

theorem sum_sq_one_apply (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖ ^ 2 = n := by
  simp only [Matrix.one_apply]
  have h : ∀ i : Fin n, ∑ j : Fin n, ‖(if i = j then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem sum_sq_submatrix_equiv {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (M : Matrix ι ι ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ‖M.submatrix e.symm e.symm i j‖ ^ 2 = ∑ p, ∑ q, ‖M p q‖ ^ 2 := by
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e.sum_comp]
  simp

theorem sum_sq_fromBlocks_unipotent {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ p : Fin m ⊕ Fin n, ∑ q : Fin m ⊕ Fin n,
      ‖(Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) X 0 1) p q‖ ^ 2 =
      (m + n : ℝ) + ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero]
  have h1 := sum_sq_one_apply m
  have h2 := sum_sq_one_apply n
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add, Finset.sum_add_distrib, h1, h2]
  ring

open OpenCell in
theorem sum_sq_openCellUnipotent (X : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :
    ∑ i, ∑ j, ‖((openCellUnipotent ℝ r t X : G) : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ) i j‖ ^ 2 =
      (r + t + 2 : ℝ) + ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [openCellUnipotent_val, sum_sq_submatrix_equiv, sum_sq_fromBlocks_unipotent]
  push_cast
  ring

theorem openCellUnipotent_inv (X : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :
    (openCellUnipotent ℝ r t X)⁻¹ = openCellUnipotent ℝ r t (-X) := by
  unfold openCellUnipotent
  rw [Shahidi.intertwiningUnipotent_neg, map_inv]

theorem realMatrixHeight_openCell (X : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :
    realMatrixHeight (openCellWeyl ℝ r t * openCellUnipotent ℝ r t X) =
      2 * ((r + t + 2 : ℝ) + ∑ i, ∑ j, X i j ^ 2) := by
  rw [RealPrincipalSeries.realMatrixHeight_unitary_mul openCellWeyl_mem_unitaryCompact]
  unfold realMatrixHeight
  simp only [Finset.sum_add_distrib]
  rw [openCellUnipotent_inv, sum_sq_openCellUnipotent, sum_sq_openCellUnipotent]
  simp only [Matrix.neg_apply, norm_neg, Real.norm_eq_abs, sq_abs]
  ring

open OpenCell in
/-- The modulus of the Levi part of an open cell point decays like `(1 + ‖X‖²)^(-N/2)`. -/
theorem leviModulus_leviOf_openCell_le (X : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :
    leviModulus ℝ r t (leviOf (openCellWeyl ℝ r t * openCellUnipotent ℝ r t X)) ≤
      (1 + ∑ i, ∑ j, X i j ^ 2) ^ (-(((r + t + 2 : ℕ) : ℝ) / 2)) := by
  set S := ∑ i, ∑ j, X i j ^ 2 with hSdef
  set g := openCellWeyl ℝ r t * openCellUnipotent ℝ r t X
  have hpk : (⟨bpart g, bpart_mem_parabolic g⟩ : (blockShape r t).parabolic ℝ).val *
      (kpart g : G) = openCellWeyl ℝ r t * openCellUnipotent ℝ r t X := bpart_mul_kpart g
  have hmod := leviModulus_openCell (kpart g).property hpk
  have hsq := norm_det_levi_one_sq (kpart g).property hpk
  have hdet := one_add_sum_norm_sq_le_det X
  simp only [Module.finrank_self, mul_one] at hmod
  change leviModulus ℝ r t (leviOf g) = _ at hmod
  rw [hmod]
  set b := ‖(levi₂ ((blockShape r t).leviProjection ℝ ⟨bpart g, bpart_mem_parabolic g⟩) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ).det‖
  have hS : 1 + S ≤ b ^ 2 := by
    rw [hsq, hSdef]
    simpa only [Real.norm_eq_abs, sq_abs] using hdet
  have hS0 : 0 < 1 + S := by
    have : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hb : 0 ≤ b := norm_nonneg _
  have hbpos : 0 < b := by nlinarith
  rw [Real.rpow_neg hS0.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos hS0 _)
  rw [div_eq_mul_inv, Real.rpow_mul hS0.le, ← Real.rpow_natCast b]
  calc ((1 + S) ^ (((r + t + 2 : ℕ) : ℝ))) ^ (2 : ℝ)⁻¹
      ≤ ((b ^ 2) ^ (((r + t + 2 : ℕ) : ℝ))) ^ (2 : ℝ)⁻¹ := by
        gcongr
    _ = b ^ (((r + t + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb, ← Real.rpow_mul hb]
        congr 1
        push_cast
        ring

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
