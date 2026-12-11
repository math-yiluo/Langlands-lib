import Langlands.Analysis.CompactTestFourierInversion
import Langlands.Representation.RealReductive.UnitaryBlockSingletonCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Product cutoffs and plane waves in unitary block coordinates -/

noncomputable section

open Function Langlands.Analysis Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ)

local notation "B" => UnitaryDiagonalBlockIndex a
local notation "One" => (PUnit : Type)
local notation "A" b:max => ProductMatrices One (unitaryDiagonalBlockRank a b)
local notation "M" => UnitaryProductBlockMatrices a
local notation "e" => unitaryBlockSingletonMatrixEquiv a

/-- In block matrix coordinates, the compact product of prescribed factor supports. -/
def unitaryBlockProductCompact (K : ∀ b : B, Compacts (A b)) : Compacts M :=
  ⟨(e).symm '' univ.pi (fun b ↦ (K b : Set (A b))),
    (isCompact_univ_pi fun b ↦ (K b).isCompact).image (e).symm.continuous⟩

/-- Multiply the individual factor cutoffs in block matrix coordinates. -/
def unitaryBlockProductCutoff {K : ∀ b : B, Compacts (A b)}
    (χ : ∀ b, 𝓓_{K b}(A b, ℂ)) : 𝓓_{unitaryBlockProductCompact a K}(M, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset (f := fun Y ↦ ∏ b, χ b (e Y b))
    (contDiff_prod fun b _ ↦ (χ b).contDiff.comp
      ((ContinuousLinearMap.proj b).comp (e).toContinuousLinearMap).contDiff)
    (fun Y hY ↦ ⟨e Y, fun b _ ↦ (χ b).support_subset
      (fun hb ↦ hY (Finset.prod_eq_zero (Finset.mem_univ b) hb)), (e).symm_apply_apply Y⟩)

@[simp]
theorem unitaryBlockProductCutoff_apply {K : ∀ b : B, Compacts (A b)}
    (χ : ∀ b, 𝓓_{K b}(A b, ℂ)) (Y : M) :
    unitaryBlockProductCutoff a χ Y = ∏ b, χ b (e Y b) := rfl

/-- A compact matrix set admits factor cutoffs that each equal one on its
projection and at zero. -/
theorem exists_unitaryBlockProductCutoff (S : Compacts M) :
    ∃ (K : ∀ b : B, Compacts (A b)) (χ : ∀ b, 𝓓_{K b}(A b, ℂ)),
      ∀ Y ∈ insert (0 : M) (S : Set M), ∀ b, χ b (e Y b) = 1 := by
  have h (b : B) : ∃ (K : Compacts (A b)) (χ : 𝓓_{K}(A b, ℂ)),
      ∀ Y ∈ insert (0 : M) (S : Set M), χ (e Y b) = 1 := by
    let T := (fun Y : M ↦ e Y b) '' insert (0 : M) (S : Set M)
    have hT : IsCompact T :=
      (S.isCompact.insert 0).image ((continuous_apply b).comp (e).continuous)
    obtain ⟨r, hr⟩ := hT.isBounded.exists_norm_le
    let R := max 1 r
    let bump : ContDiffBump (0 : A b) := ⟨R, R + 1,
      zero_lt_one.trans_le (le_max_left _ _), lt_add_one _⟩
    let K : Compacts (A b) := ⟨Metric.closedBall 0 bump.rOut, isCompact_closedBall _ _⟩
    let χ : 𝓓_{K}(A b, ℂ) := ContDiffMapSupportedIn.of_support_subset
      (f := Complex.ofRealCLM ∘ bump.toFun)
      (Complex.ofRealCLM.contDiff.comp bump.contDiff)
      (by
        intro Y hY
        have hsupport : Y ∈ support bump.toFun := by
          rw [mem_support] at hY ⊢
          intro hzero
          apply hY
          change (bump.toFun Y : ℂ) = 0
          rw [hzero, Complex.ofReal_zero]
        exact Metric.ball_subset_closedBall (bump.support_eq ▸ hsupport))
    refine ⟨K, χ, fun Y hY ↦ ?_⟩
    have hy : e Y b ∈ Metric.closedBall (0 : A b) bump.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hr _ ⟨Y, hY, rfl⟩).trans (le_max_right _ _)
    exact congrArg Complex.ofReal (bump.one_of_mem_closedBall hy)
  choose K χ hχ using h
  exact ⟨K, χ, fun Y hY b ↦ hχ b Y hY⟩

/-- Restrict a real covector to matrices supported in one eigenvalue block. -/
def unitaryBlockRestrictCovector (b : B) (ξ : M →L[ℝ] ℝ) : A b →L[ℝ] ℝ :=
  ξ.comp ((e).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun b ↦ A b) b))

theorem norm_unitaryBlockRestrictCovector_le (b : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : M →L[ℝ] ℝ, ‖unitaryBlockRestrictCovector a b ξ‖ ≤ C * ‖ξ‖ := by
  let L := (e).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun b ↦ A b) b)
  exact ⟨‖L‖, norm_nonneg _, fun ξ ↦ by
    rw [mul_comm]
    exact ξ.opNorm_comp_le L⟩

/-- A plane wave times the product cutoff is the product of the localized
plane waves of the restricted covectors. -/
theorem fixedSupportPlaneWaveTest_unitaryBlockProductCutoff {K : ∀ b : B, Compacts (A b)}
    (χ : ∀ b, 𝓓_{K b}(A b, ℂ)) (ξ : M →L[ℝ] ℝ) :
    (fixedSupportPlaneWaveTest ξ (unitaryBlockProductCutoff a χ) : M → ℂ) =
      fun Y ↦ ∏ b, fixedSupportPlaneWaveTest (unitaryBlockRestrictCovector a b ξ) (χ b) (e Y b) := by
  funext Y
  simp only [fixedSupportPlaneWaveTest_apply, unitaryBlockProductCutoff_apply, Finset.prod_mul_distrib]
  congr 1
  have hξ : (∑ b : B, unitaryBlockRestrictCovector a b ξ (e Y b)) = ξ Y := by
    simpa only [unitaryBlockRestrictCovector, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using ContinuousLinearMap.sum_comp_single ℝ (fun b ↦ A b)
        (ξ.comp (e).symm.toContinuousLinearMap) (e Y)
  simp only [planeWave]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, hξ]

end Langlands.RealReductive
