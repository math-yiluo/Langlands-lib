import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootCharacterDifferential

/-! # Analytically integral shifts for a compact Cartan -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The additive subgroup of differentials of continuous characters of the compact Cartan
subgroup. -/
def analyticallyIntegralForms (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : AddSubgroup (𝔱 →ₗ[ℝ] ℂ) where
  carrier := {ν | R.IsAnalyticallyIntegral 𝔱 ν}
  zero_mem' := by
    refine ⟨1, continuous_const, fun X b hb => ?_⟩
    simp
  add_mem' := by
    rintro ν₁ ν₂ ⟨ξ₁, hc₁, hd₁⟩ ⟨ξ₂, hc₂, hd₂⟩
    refine ⟨ξ₁ * ξ₂, hc₁.mul hc₂, fun X b hb => ?_⟩
    simp only [MonoidHom.mul_apply, Units.val_mul, hd₁ X b hb, hd₂ X b hb,
      LinearMap.add_apply, Complex.exp_add]
  neg_mem' := by
    rintro ν ⟨ξ, hc, hd⟩
    refine ⟨ξ⁻¹, hc.inv, fun X b hb => ?_⟩
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, hd X b hb,
      LinearMap.neg_apply, Complex.exp_neg]

/-- Every root of a compact Cartan is the differential of a continuous character. -/
theorem isAnalyticallyIntegral_of_isRoot (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) :
    R.IsAnalyticallyIntegral 𝔱 α := by
  have hrank := R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan
    (show R.IsCartanRoot 𝔱 α from hα)
  simpa only [hrank, one_nsmul] using R.isAnalyticallyIntegral_finrank_smul h𝔱 α

/-- Twice the half sum of positive roots at a compact Cartan is analytically integral. -/
theorem isAnalyticallyIntegral_two_rho (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    R.IsAnalyticallyIntegral 𝔱 (2 • rho Δ) := by
  classical
  have hfinite : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => IsPositiveSystem.isRoot R 𝔱 hΔ h
  have hsum : 2 • rho Δ = ∑ α ∈ hfinite.toFinset, α := by
    rw [two_nsmul, rho, ← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul,
      finsum_mem_eq_finite_toFinset_sum _ hfinite]
  rw [hsum]
  exact (R.analyticallyIntegralForms 𝔱).sum_mem fun α hα =>
    R.isAnalyticallyIntegral_of_isRoot h𝔱 (IsPositiveSystem.isRoot R 𝔱 hΔ
      (hfinite.mem_toFinset.mp hα))

/-- Adding twice the half sum of positive roots preserves the integral shift condition for that
chamber. -/
theorem isAnalyticallyIntegral_add_two_rho_sub_rho (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) :
    R.IsAnalyticallyIntegral 𝔱 (lam + 2 • rho Δ - rho Δ) := by
  rw [add_sub_right_comm]
  exact (R.analyticallyIntegralForms 𝔱).add_mem hlam (R.isAnalyticallyIntegral_two_rho h𝔱 hΔ)

end Langlands.RealReductive.RealReductiveGroup
