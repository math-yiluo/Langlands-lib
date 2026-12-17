import Langlands.Endoscopy.Real.RealEllipticBigCellStatement
import Langlands.GroupScheme.Absolute.BruhatCoveringProof

/-! # Opposite Bruhat covering for the normalization of Kostant diagonalizers -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Real

universe u

/-- Translate the absolute Bruhat covering by a normalizer point carrying
the first radical into the opposite one under inverse conjugation. -/
theorem realEllipticBigCell : RealEllipticBigCellStatement.{u} := by
  intro k _ _ G B T b t hG hbt U V hrad g
  obtain ⟨w, hw⟩ := hrad.longest
  obtain ⟨x, y, n, hg⟩ := absoluteBruhatCovering k G hG B T b t hbt (g * w.val⁻¹)
  obtain ⟨u₁, hu₁, d₁, hx⟩ := hrad.factor x
  obtain ⟨u₂, hu₂, d₂, hy⟩ := hrad.factor y⁻¹
  rw [GrpObj.inv_comp] at hy
  rw [hx, inv_eq_iff_eq_inv.mp hy, mul_inv_rev] at hg
  refine ⟨u₁, hu₁, d₁ * n * d₂⁻¹ * w, _, hw _ (U.inv_mem hu₂), ?_⟩
  rw [mul_inv_eq_iff_eq_mul.mp hg]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left]

end Langlands.Endoscopy.Real
