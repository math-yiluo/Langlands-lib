import Langlands.Representation.RealReductive.CartanLengthConjugation

/-! # The Cartan length of a product -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.Shimura NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "ι" => Fin (Module.finrank ℝ A)
local notation "Mat" => Matrix ι ι ℂ

open private complexRegularMatrixUnit complexRegularMatrix_selfAdjoint norm_exp_le_exp_iff
  norm_le_of_signed_exp_norm_le exists_matrix_norm_comparison matrix_norm_polar from
  Langlands.Representation.RealReductive.CartanLengthConjugation

local notation "ρ" => R.complexRegularMatrix
local notation "ρG" => complexRegularMatrixUnit R

/-- The larger of one and the operator norms of the faithful matrix of `g`
and its inverse. -/
def cartanMatrixRadius (g : G) : ℝ :=
  max 1 (max ‖(ρG g : Mat)‖ ‖(ρG g⁻¹ : Mat)‖)

theorem one_le_cartanMatrixRadius (g : G) : 1 ≤ R.cartanMatrixRadius g :=
  le_max_left _ _

theorem cartanMatrixRadius_mul_le (g h : G) :
    R.cartanMatrixRadius (g * h) ≤ R.cartanMatrixRadius g * R.cartanMatrixRadius h := by
  have hPos (x : G) : 0 ≤ R.cartanMatrixRadius x :=
    zero_le_one.trans (R.one_le_cartanMatrixRadius x)
  have hNorm (x : G) : ‖(ρG x : Mat)‖ ≤ R.cartanMatrixRadius x :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hInv (x : G) : ‖(ρG x⁻¹ : Mat)‖ ≤ R.cartanMatrixRadius x :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine max_le (one_le_mul_of_one_le_of_one_le (R.one_le_cartanMatrixRadius g)
    (R.one_le_cartanMatrixRadius h)) (max_le ?_ ?_)
  · rw [map_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hNorm g) (hNorm h) (norm_nonneg _) (hPos g))
  · rw [mul_inv_rev, map_mul, Units.val_mul, mul_comm (R.cartanMatrixRadius g)]
    exact (norm_mul_le _ _).trans (mul_le_mul (hInv h) (hInv g) (norm_nonneg _) (hPos h))

private theorem cartanMatrixRadius_polar [Nonempty ι] (k : R.maximalCompact) (X : R.pSpace) :
    R.cartanMatrixRadius ((k : G) * R.exp (X : R.lieAlgebra)) =
      Real.exp ‖ρ (X : A)‖ := by
  rw [cartanMatrixRadius, (matrix_norm_polar R k X).1, (matrix_norm_polar R k X).2]
  let a := ρ (X : A)
  change max 1 (max ‖NormedSpace.exp a‖ ‖NormedSpace.exp (-a)‖) = Real.exp ‖a‖
  have ha := complexRegularMatrix_selfAdjoint R X
  have hb (b : Mat) (h : IsSelfAdjoint b) : ‖NormedSpace.exp b‖ ≤ Real.exp ‖b‖ :=
    (norm_exp_le_exp_iff h _).2 fun t ht =>
      (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
  refine le_antisymm
    (max_le (Real.one_le_exp (norm_nonneg _))
      (max_le (hb a ha) (by simpa only [norm_neg] using hb (-a) ha.neg))) ?_
  let M := max 1 (max ‖NormedSpace.exp a‖ ‖NormedSpace.exp (-a)‖)
  have hM : 1 ≤ M := le_max_left _ _
  change Real.exp ‖a‖ ≤ M
  rw [← Real.exp_log (zero_lt_one.trans_le hM), Real.exp_le_exp]
  apply norm_le_of_signed_exp_norm_le ha (Real.log_nonneg hM)
  · rw [Real.exp_log (zero_lt_one.trans_le hM)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [Real.exp_log (zero_lt_one.trans_le hM)]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- The Cartan length of a product is bounded by a fixed multiple of the
sum of the two lengths. -/
theorem exists_cartanLength_mul_le (R : RealReductiveGroup A G) :
    ∃ L : ℝ, 0 < L ∧ ∀ g h : G,
      R.cartanLength (g * h) ≤ L * (R.cartanLength g + R.cartanLength h) := by
  let ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain (_ | hNontrivial) := subsingleton_or_nontrivial A
  · have hz (g : G) : R.cartanLength g = 0 := by
      rw [← e.apply_symm_apply g, he, R.cartanLength_cartanMap]
      rw [Subsingleton.elim ((((e.symm g).2 : R.lieAlgebra) : A)) 0]
      simp
    exact ⟨1, zero_lt_one, fun _ _ => by simp [hz]⟩
  let : Nonempty ι := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨C, hC, D, hD, hComp⟩ := exists_matrix_norm_comparison R
  have hBound (g : G) :
      Real.exp (R.cartanLength g / D) ≤ R.cartanMatrixRadius g ∧
      R.cartanMatrixRadius g ≤ Real.exp (C * R.cartanLength g) := by
    let k := (e.symm g).1
    let X := (e.symm g).2
    have hg : g = (k : G) * R.exp (X : R.lieAlgebra) := by
      rw [← R.cartanMap_apply k X, ← he]
      exact (e.apply_symm_apply g).symm
    obtain ⟨hUpper, hLower⟩ := hComp X
    have hlen : R.cartanLength ((k : G) * R.exp (X : R.lieAlgebra)) =
        R.cartanLength (R.exp (X : R.lieAlgebra)) := by
      simpa using R.cartanLength_mul_exp_mul k 1 X
    rw [hg, R.cartanMatrixRadius_polar k X, hlen, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨(div_le_iff₀ hD).2 (by simpa only [mul_comm] using hLower), hUpper⟩
  refine ⟨D * C, mul_pos hD hC, fun g h => ?_⟩
  have hProd := calc
    Real.exp (R.cartanLength (g * h) / D) ≤ R.cartanMatrixRadius (g * h) :=
      (hBound (g * h)).1
    _ ≤ R.cartanMatrixRadius g * R.cartanMatrixRadius h := R.cartanMatrixRadius_mul_le g h
    _ ≤ Real.exp (C * R.cartanLength g) * Real.exp (C * R.cartanLength h) :=
      mul_le_mul (hBound g).2 (hBound h).2 (zero_le_one.trans (R.one_le_cartanMatrixRadius h))
        (Real.exp_nonneg _)
    _ = Real.exp (C * (R.cartanLength g + R.cartanLength h)) := by
      rw [← Real.exp_add, mul_add]
  calc
    R.cartanLength (g * h) ≤ C * (R.cartanLength g + R.cartanLength h) * D :=
      (div_le_iff₀ hD).1 (Real.exp_le_exp.1 hProd)
    _ = _ := by ring

end Langlands.RealReductive.RealReductiveGroup
