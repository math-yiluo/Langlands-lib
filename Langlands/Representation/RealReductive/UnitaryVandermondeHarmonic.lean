import Langlands.Representation.RealReductive.UnitaryAlternatingDegree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Harmonicity of the block Vandermonde polynomial

The polynomial Laplacian preserves block alternation and lowers degree.
The determinant description of the block Vandermonde gives alternation
and its minimum possible degree.
-/

open Function Matrix MvPolynomial
open scoped BigOperators Classical

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] (r : ι → ℕ)
local notation "Coordinates" => (Σ i : ι, Fin (r i))
local notation "P" => MvPolynomial Coordinates ℝ

omit [Fintype ι] in
private def blockVandermondeDet (i : ι) : P :=
  (Matrix.vandermonde (fun k : Fin (r i) => -X ⟨i, k⟩)).det

/-- The real product of the within-block ordered differences. -/
def unitaryBlockVandermondePolynomial : P :=
  ∏ i : ι, blockVandermondeDet r i

theorem unitaryBlockVandermondePolynomial_eq_prod :
    unitaryBlockVandermondePolynomial r =
      ∏ i : ι, ∏ a : Fin (r i), ∏ b : Fin (r i),
        if a < b then X (⟨i, a⟩ : Coordinates) - X ⟨i, b⟩ else 1 := by
  simp only [unitaryBlockVandermondePolynomial, blockVandermondeDet, Matrix.det_vandermonde,
    neg_sub_neg]
  simp only [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

omit [Fintype ι] in
private theorem rename_blockVandermondeDet_same (i : ι) {a b : Fin (r i)} (hab : a ≠ b) :
    rename (Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩) (blockVandermondeDet r i) =
      -blockVandermondeDet r i := by
  let e := Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩
  let w := Equiv.swap a b
  have he (k : Fin (r i)) : e ⟨i, k⟩ = ⟨i, w k⟩ := by
    rcases eq_or_ne k a with rfl | ha
    · simp [e, w]
    rcases eq_or_ne k b with rfl | hb
    · simp [e, w]
    have hka : (⟨i, k⟩ : Coordinates) ≠ ⟨i, a⟩ := fun h => ha (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hkb : (⟨i, k⟩ : Coordinates) ≠ ⟨i, b⟩ := fun h => hb (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [show e ⟨i, k⟩ = ⟨i, k⟩ from Equiv.swap_apply_of_ne_of_ne hka hkb,
      show w k = k from Equiv.swap_apply_of_ne_of_ne ha hb]
  let V := Matrix.vandermonde (fun k : Fin (r i) => -X (⟨i, k⟩ : Coordinates) : Fin (r i) → P)
  have hmap : V.map (rename e) = V.submatrix w id := by
    ext k l
    simp only [V, Matrix.map_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply, map_pow,
      map_neg, rename_X, he, id_eq]
  change rename e V.det = -V.det
  rw [AlgHom.map_det]
  change (V.map (rename e)).det = -V.det
  rw [hmap, Matrix.det_permute, Equiv.Perm.sign_swap hab]
  simp

omit [Fintype ι] in
private theorem rename_blockVandermondeDet_other (i j : ι) (hji : j ≠ i) (a b : Fin (r i)) :
    rename (Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩) (blockVandermondeDet r j) =
      blockVandermondeDet r j := by
  let e := Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩
  let V := Matrix.vandermonde (fun k : Fin (r j) => -X (⟨j, k⟩ : Coordinates) : Fin (r j) → P)
  change rename e V.det = V.det
  rw [AlgHom.map_det]
  congr 1
  ext k l : 1
  have he : e ⟨j, k⟩ = ⟨j, k⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hji (congrArg Sigma.fst h))
      (fun h => hji (congrArg Sigma.fst h))
  change rename e (V k l) = V k l
  simp only [V, Matrix.vandermonde_apply, map_pow, map_neg, rename_X, he]

theorem isBlockAlternating_unitaryBlockVandermondePolynomial :
    IsBlockAlternating r (unitaryBlockVandermondePolynomial r) := by
  intro i a b hab
  let e := Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩
  change rename e (∏ j, blockVandermondeDet r j) = -(∏ j, blockVandermondeDet r j)
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => rename e (blockVandermondeDet r j))
    (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (blockVandermondeDet r) (Finset.mem_univ i)]
  rw [show rename e (blockVandermondeDet r i) = -blockVandermondeDet r i from
    rename_blockVandermondeDet_same r i hab, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun j hj =>
    rename_blockVandermondeDet_other r i j (Finset.mem_erase.mp hj).1 a b

omit [Fintype ι] in
private theorem isHomogeneous_blockVandermondeDet (i : ι) :
    (blockVandermondeDet r i).IsHomogeneous (∑ k : Fin (r i), k.val) := by
  rw [blockVandermondeDet, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro w _
  have h := IsHomogeneous.prod Finset.univ
    (fun k : Fin (r i) => (-X (⟨i, w k⟩ : Coordinates) : P) ^ k.val)
    (fun k => k.val) (fun k _ => by simpa only [one_mul] using
      (isHomogeneous_X ℝ (⟨i, w k⟩ : Coordinates)).neg.pow k.val)
  -- The sign is an integer scalar.
  change Equiv.Perm.sign w • (∏ k : Fin (r i), (-X (⟨i, w k⟩ : Coordinates) : P) ^ k.val)
    ∈ homogeneousSubmodule Coordinates ℝ (∑ k : Fin (r i), k.val)
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  exact (homogeneousSubmodule Coordinates ℝ (∑ k : Fin (r i), k.val)).smul_mem _ h

theorem isHomogeneous_unitaryBlockVandermondePolynomial :
    (unitaryBlockVandermondePolynomial r).IsHomogeneous (blockVandermondeDegree r) :=
  IsHomogeneous.prod _ _ _ (fun i _ => isHomogeneous_blockVandermondeDet r i)

omit [Fintype ι] in
/-- The sum of the second partial derivatives in polynomial coordinates. -/
def cartanPolynomialLaplacian {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i : σ, pderiv i (pderiv i f)

omit [Fintype ι] in
theorem cartanPolynomialLaplacian_rename {σ : Type*} [Fintype σ]
    (e : Equiv.Perm σ) (f : MvPolynomial σ ℝ) :
    cartanPolynomialLaplacian (rename e f) = rename e (cartanPolynomialLaplacian f) := by
  unfold cartanPolynomialLaplacian
  rw [← Equiv.sum_comp e (fun i => pderiv i (pderiv i (rename e f)))]
  simp only [pderiv_rename e.injective, map_sum]

/-- The block Vandermonde is harmonic. The Laplacian is alternating
and has degree strictly below the minimum alternating degree whenever
the degree of the Vandermonde is positive. -/
theorem cartanPolynomialLaplacian_unitaryBlockVandermondePolynomial :
    cartanPolynomialLaplacian (unitaryBlockVandermondePolynomial r) = 0 := by
  have h := isHomogeneous_unitaryBlockVandermondePolynomial r
  by_cases hn : blockVandermondeDegree r = 0
  · have h0 : (unitaryBlockVandermondePolynomial r).IsHomogeneous 0 := hn ▸ h
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0]
    simp [cartanPolynomialLaplacian]
  apply eq_zero_of_isBlockAlternating_of_totalDegree_lt r
  · intro i a b hab
    rw [← cartanPolynomialLaplacian_rename,
      isBlockAlternating_unitaryBlockVandermondePolynomial r i a b hab]
    simp [cartanPolynomialLaplacian, Finset.sum_neg_distrib]
  · refine (IsHomogeneous.totalDegree_le ?_).trans_lt
      (show blockVandermondeDegree r - 1 - 1 < blockVandermondeDegree r by omega)
    exact IsHomogeneous.sum _ _ _ (fun _ _ => h.pderiv.pderiv)

end

end Langlands.RealReductive
