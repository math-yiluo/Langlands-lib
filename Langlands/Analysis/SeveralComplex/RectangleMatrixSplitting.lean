import Langlands.Analysis.SeveralComplex.RectangleUnipotentSplitting
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Splitting off-diagonal matrix transitions -/

open Complex Matrix Set
open scoped Matrix.Norms.Operator

namespace Langlands.Analysis.SeveralComplex

/-- In the finite-dimensional operator norm, a matrix function is analytic exactly
when all its entries are analytic. -/
theorem analyticOnNhd_matrix_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m n : Type} [Fintype m] [Fintype n] {O : Set E} {A : E → Matrix m n ℂ} :
    AnalyticOnNhd ℂ A O ↔ ∀ i j, AnalyticOnNhd ℂ (fun p => A p i j) O := by
  constructor
  · intro h i j p hp
    exact ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt (A p)).comp (h p hp)
  · intro h p hp
    exact ((ofLinearEquiv ℂ).toContinuousLinearMap.analyticAt _).comp
      (AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => h i j p hp)))

private theorem fromBlocks_one_add_upper
    {m n : Type*} [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) + fromBlocks 0 A 0 0 = fromBlocks 1 A 0 1 := by
  rw [← fromBlocks_one, fromBlocks_add]
  simp

private theorem fromBlocks_one_add_lower
    {m n : Type*} [DecidableEq m] [DecidableEq n] (B : Matrix n m ℂ) :
    (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) + fromBlocks 0 0 B 0 = fromBlocks 1 0 B 1 := by
  rw [← fromBlocks_one, fromBlocks_add]
  simp

/-- Analytic, invertible factors for the product of two opposite block unipotents
defined near the common face of two closed half-strips. -/
theorem exists_block_matrix_split_near_rectangle_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {K : Set E} (hK : IsCompact K) {s c d : ℝ} (hcd : c ≤ d)
    {O : Set (E × ℂ)} (hO : IsOpen O) (hface : K ×ˢ ({s} ×ℂ Icc c d) ⊆ O)
    {A : E × ℂ → Matrix m n ℂ} {B : E × ℂ → Matrix n m ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun p => A p i j) O)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun p => B p i j) O) :
    ∃ L R : Set (E × ℂ), IsOpen L ∧ IsOpen R ∧
      K ×ˢ (Iic s ×ℂ Icc c d) ⊆ L ∧ K ×ˢ (Ici s ×ℂ Icc c d) ⊆ R ∧
      L ∩ R ⊆ O ∧ ∃ P Q : E × ℂ → Matrix (m ⊕ n) (m ⊕ n) ℂ,
      (∀ i j, AnalyticOnNhd ℂ (fun p => P p i j) L) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun p => Q p i j) R) ∧
      (∀ p ∈ L, IsUnit (P p)) ∧ (∀ p ∈ R, IsUnit (Q p)) ∧
      ∀ p ∈ L ∩ R, (fromBlocks 1 (A p) 0 1 * fromBlocks 1 0 (-B p) 1) * Q p = P p := by
  let upper : Matrix m n ℂ →ₗ[ℂ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := fun x => fromBlocks 0 x 0 0
      map_add' := fun x y => by rw [fromBlocks_add]; simp
      map_smul' := fun r x => by rw [fromBlocks_smul]; simp }
  let lower : Matrix n m ℂ →ₗ[ℂ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    { toFun := fun x => fromBlocks 0 0 x 0
      map_add' := fun x y => by rw [fromBlocks_add]; simp
      map_smul' := fun r x => by rw [fromBlocks_smul]; simp }
  let U := upper.toContinuousLinearMap
  let V := lower.toContinuousLinearMap
  have hU (x) : U x * U x = 0 := by
    change (fromBlocks 0 x 0 0 : Matrix (m ⊕ n) (m ⊕ n) ℂ) * fromBlocks 0 x 0 0 = 0
    simp [fromBlocks_multiply]
  have hV (x) : V x * V x = 0 := by
    change (fromBlocks 0 0 x 0 : Matrix (m ⊕ n) (m ⊕ n) ℂ) * fromBlocks 0 0 x 0 = 0
    simp [fromBlocks_multiply]
  have h1 : ‖(1 : Matrix (m ⊕ n) (m ⊕ n) ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  have ha := analyticOnNhd_matrix_iff.mpr hA
  have hb : AnalyticOnNhd ℂ (fun p => -B p) O :=
    fun p hp => ((analyticOnNhd_matrix_iff.mpr hB) p hp).neg
  obtain ⟨L, R, hL, hR, hKL, hKR, hLR, P, Q, hP, hQ, hPu, hQu, heq⟩ :=
    exists_unipotent_split_near_rectangle_face h1 U V hU hV hK hcd hO hface ha hb
  refine ⟨L, R, hL, hR, hKL, hKR, hLR, P, Q, analyticOnNhd_matrix_iff.mp hP,
    analyticOnNhd_matrix_iff.mp hQ, hPu, hQu, fun p hp => ?_⟩
  have h := heq p hp
  change ((1 + fromBlocks 0 (A p) 0 0) * (1 + fromBlocks 0 0 (-B p) 0)) * Q p = P p at h
  simpa only [fromBlocks_one_add_upper, fromBlocks_one_add_lower] using h

end Langlands.Analysis.SeveralComplex
