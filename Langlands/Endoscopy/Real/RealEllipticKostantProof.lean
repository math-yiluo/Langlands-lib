import Langlands.Endoscopy.Real.RealEllipticKostantStatement

/-! # Changing the diagonalizer in the splitting cocycle -/

namespace Langlands.Endoscopy.Real

open EllipticKostant EllipticSplitting

universe u v w

/-- The torus element comparing the two diagonalizers supplies the same boundary
for every choice of a-data. -/
theorem realEllipticKostant : RealEllipticKostantStatement.{u,v,w} := by
  intro G L X _ _ _ n U V φ H Z a c ι l S τ coord hl hr hg k h hk he hσ
  obtain ⟨g, hnorm, hgZ⟩ := hg
  have hkg : (k * g)⁻¹ * S (k * g) =
      ι (correction l (c * a)) * representative φ (Fin.last n) := by
    rw [map_mul, hk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact cocycle coord hl hr g hnorm hgZ
  obtain ⟨d, hd⟩ := hr.regular ((k * g)⁻¹ * h) (by
    rw [mul_smul, inv_smul_eq_iff, he, mul_smul, hgZ])
  -- For this one point, h ι(d⁻¹) h⁻¹ simplifies to (kg) h⁻¹.
  have hmove := hσ d⁻¹
  rw [map_inv ι, hd, mul_inv_rev, inv_inv, mul_inv_cancel_left, map_mul S,
    map_inv S, map_inv sigma, eq_mul_inv_iff_mul_eq] at hmove
  have hbase : transported ι S h (representative φ (Fin.last n)) (correction l (c * a)) =
      ι (delta d) := by
    rw [transported, ← hkg, mul_assoc ((k * g)⁻¹), mul_assoc ((k * g)⁻¹), hmove,
      ← mul_assoc, ← hd, ← map_mul, ← div_eq_mul_inv]
    rfl
  refine ⟨d, fun b => ?_⟩
  have hb : correction l b = correction l (b / (c * a)) * correction l (c * a) := by
    rw [← map_mul, div_mul_cancel]
  rw [hb, transported_mul, hbase, map_mul ι]

end Langlands.Endoscopy.Real
