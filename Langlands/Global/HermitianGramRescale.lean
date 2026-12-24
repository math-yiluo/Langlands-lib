import Langlands.Global.HermitianDualGram
import Langlands.Global.HermitianScaledOrder
import Langlands.Global.HermitianPlaneUnfolding

/-! # A common denominator for dual Gram charts -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
namespace Langlands.Global.WeilSiegel

variable {B D ι : Type} [Ring B] [Algebra ℚ B] [DivisionRing D] [Algebra ℚ D]
    {σ : AlgebraInvolution ℚ B} {θ : AlgebraInvolution ℚ D}
    {N : ℕ} (hN : 0 < N)

/-- Divide a Gram coefficient by `N`, with inverse given by an integer multiple. -/
def divideGramEntry {N : ℕ} (hN : 0 < N) (x : Dˣ) : Dˣ where
  val := (N:ℚ)⁻¹ • (x:D)
  inv := N • (↑x⁻¹:D)
  val_inv := by
    have h : (N:ℚ) ≠ 0 := by positivity
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ h, x.mul_inv]
  inv_val := by
    have h : (N:ℚ) ≠ 0 := by positivity
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_mul_assoc, mul_smul_comm,
      smul_inv_smul₀ h, x.inv_mul]

theorem divideGramEntry_inv_fixed {x : Dˣ} (hx : θ (x:D) = x) :
    θ (↑(divideGramEntry hN x)⁻¹:D) = (↑(divideGramEntry hN x)⁻¹:D) := by
  change θ.linear (N • (↑x⁻¹:D)) = N • (↑x⁻¹:D)
  rw [map_nsmul, ← θ.units_val, θ.units_inv, show θ.units x = x from Units.ext hx]

section Matrix
variable [Fintype ι] [DecidableEq ι] {e : B ≃ₐ[ℚ] Matrix ι ι D} {d d' : ι → Dˣ}
local notation "M" => Matrix ι ι D

theorem diagonalGramUnit_divide (d : ι → Dˣ) :
    (diagonalGramUnit (divideGramEntry hN ∘ d) : M) = (N:ℚ)⁻¹ • (diagonalGramUnit d : M) := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonalGramUnit_val,Matrix.diagonal_apply_eq,Matrix.smul_apply,
      diagonalGramUnit_val,Matrix.diagonal_apply_eq]
    rfl
  · rw [diagonalGramUnit_val, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply,
      diagonalGramUnit_val, Matrix.diagonal_apply_ne _ h]
    rw [Algebra.smul_def, mul_zero]

/-- Dividing every coefficient by the same positive integer preserves the adjoint. -/
theorem matrixAdjoint_divide (h : IsMatrixAdjoint σ θ e (diagonalGramUnit d)) :
    IsMatrixAdjoint σ θ e (diagonalGramUnit (divideGramEntry hN ∘ d)) := by
  constructor
  · rw [diagonalGramUnit_divide, (θ.matrixStar ι).apply_smul, h.hermitian]
  · intro z
    rw [diagonalGramUnit_divide, mul_smul_comm, smul_mul_assoc, h.adjoint]

theorem diagonalGramUnit_divide_mul {z : M} (hz : (diagonalGramUnit d : M) * z = diagonalGramUnit d') :
    (diagonalGramUnit (divideGramEntry hN ∘ d) : M) * z =
      diagonalGramUnit (divideGramEntry hN ∘ d') := by
  rw [diagonalGramUnit_divide, diagonalGramUnit_divide, smul_mul_assoc, hz]
end Matrix

private theorem exists_common_order_multiple [Fintype ι] {Λ : Subring D}
    (hspan : Submodule.span ℚ (Λ : Set D) = ⊤) (z : ι → D) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, m • z j ∈ Λ := by
  classical
  choose n hn hz using fun i => exists_nsmul_mem_order hspan (z i)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => hn i, fun j => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
  rw [hk,Nat.mul_comm,mul_smul]
  exact Λ.toAddSubgroup.nsmul_mem (hz j) k

private theorem exists_dual_level {Λ : Subring D} (x : Dˣ) (hx : θ (x:D) = x)
    (hint : N • ((2:ℚ)⁻¹ • (↑x⁻¹:D)) ∈ Λ) :
    ∃ i : rationalLevels θ, planeParameter θ i + θ (planeParameter θ i) = (↑(divideGramEntry hN x)⁻¹:D) ∧
      planeParameter θ i ∈ Λ := by
  let t : D := ↑(divideGramEntry hN x)⁻¹
  have ht : θ t = t := divideGramEntry_inv_fixed hN hx
  let i : rationalLevels θ := ⟨-t,sub_eq_zero.mpr (by change θ (-t) = -t; rw [map_neg,ht])⟩
  refine ⟨i,neg_injective (planeParameter_level θ i),?_⟩
  change (2:ℚ)⁻¹ • (- -t) ∈ Λ
  rw [neg_neg]
  change (2:ℚ)⁻¹ • (N • (↑x⁻¹:D)) ∈ Λ
  rwa [smul_comm]

/-- One rescaling makes the common dual block and both plane parameters
integral. The two levels have traces prescribed by the respective dual entries. -/
theorem exists_integralDualScale [Fintype ι] {Λ : Subring D}
    (hspan : Submodule.span ℚ (Λ : Set D) = ⊤) (c : ι → Dˣ)
    (x y : Dˣ) (hx : θ (x:D) = x) (hy : θ (y:D) = y) :
    ∃ (N : ℕ) (hN : 0 < N) (i i' : rationalLevels θ),
      (∀ j, (↑(divideGramEntry hN (c j))⁻¹:D) ∈ Λ) ∧
      planeParameter θ i + θ (planeParameter θ i) = (↑(divideGramEntry hN x)⁻¹:D) ∧
      planeParameter θ i' + θ (planeParameter θ i') = (↑(divideGramEntry hN y)⁻¹:D) ∧
      planeParameter θ i ∈ Λ ∧ planeParameter θ i' ∈ Λ := by
  let z : Option (Option ι) → D := fun j => j.elim ((2:ℚ)⁻¹ • (↑x⁻¹:D))
    (fun k => k.elim ((2:ℚ)⁻¹ • (↑y⁻¹:D)) (fun l => (↑(c l)⁻¹:D)))
  obtain ⟨M,hM,hm⟩ := exists_common_order_multiple hspan z
  obtain ⟨i,hi,hb⟩ := exists_dual_level hM x hx (hm none)
  obtain ⟨i',hi',hb'⟩ := exists_dual_level hM y hy (hm (some none))
  exact ⟨M,hM,i,i',fun j => hm (some (some j)),hi,hi',hb,hb'⟩

end Langlands.Global.WeilSiegel
