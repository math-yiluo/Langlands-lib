import Langlands.Algebra.HarishChandra.LieRootChart
import Langlands.Algebra.HarishChandra.RankOneFormalConjugation

/-!
# Rank-one conjugation inside a Lie algebra
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

variable {A M : Type*} [CommRing A] [Algebra ℚ A] [LieRing M] [LieAlgebra A M]

/-- In the span of a normalized root triple, the two inner exponentials
give the polynomial coordinate formulas of `exists_rankOne_arcs`. -/
theorem rankOne_innerExp
    (h e f z : M) (hhe : ⁅h, e⁆ = (2 : A) • e) (hhf : ⁅h, f⁆ = -(2 : A) • f)
    (hef : ⁅e, f⁆ = h) (hez : ⁅e, z⁆ = 0) (hfz : ⁅f, z⁆ = 0)
    (r u v : A) (he : IsNilpotent (LieAlgebra.ad A M (u • e)))
    (hf : IsNilpotent (LieAlgebra.ad A M (v • f))) :
    innerExp (u • e) he (innerExp (v • f) hf (z + r • h)) =
      z + (r + u * (2 * r * v)) • h +
        (-(2 * r * u) - u ^ 2 * (2 * r * v)) • e + (2 * r * v) • f := by
  have hfh : ⁅f, h⁆ = (2 : A) • f := by rw [← lie_skew, hhf, neg_smul, neg_neg]
  have heh : ⁅e, h⁆ = -(2 : A) • e := by rw [← lie_skew, hhe, neg_smul]
  let c := 2 * r * v
  have hf1 : ⁅v • f, z + r • h⁆ = c • f := by
    rw [smul_lie, lie_add, lie_smul, hfz, zero_add, hfh]
    simp only [smul_smul, c]
    ring_nf
  have hf2 : ⁅v • f, ⁅v • f, z + r • h⁆⁆ = 0 := by
    rw [hf1, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hfExp : innerExp (v • f) hf (z + r • h) = z + r • h + c • f := by
    rw [innerExp_apply_of_cube_eq_zero _ _ _ (by rw [hf2, lie_zero]), hf2, hf1,
      smul_zero, add_zero]
  let w := z + r • h + c • f
  have he1 : ⁅u • e, w⁆ = -(2 * r * u) • e + (u * c) • h := by
    dsimp only [w]
    rw [smul_lie, lie_add, lie_add, hez, zero_add, lie_smul, lie_smul, heh, hef]
    simp only [smul_add, smul_smul]
    ring_nf
  have he2 : ⁅u • e, ⁅u • e, w⁆⁆ = -(2 * u ^ 2 * c) • e := by
    rw [he1, smul_lie, lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add, heh]
    simp only [smul_smul]
    ring_nf
  have he3 : ⁅u • e, ⁅u • e, ⁅u • e, w⁆⁆⁆ = 0 := by
    rw [he2, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  rw [hfExp]
  change innerExp (u • e) he w =
    z + (r + u * c) • h + (-(2 * r * u) - u ^ 2 * c) • e + c • f
  rw [innerExp_apply_of_cube_eq_zero _ _ _ he3, he2, he1, smul_smul]
  have htwo : algebraMap ℚ A (2 : ℚ)⁻¹ * (2 : A) = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have hhalf : algebraMap ℚ A (2 : ℚ)⁻¹ * -(2 * u ^ 2 * c) = -(u ^ 2 * c) := by
    calc
      _ = -((algebraMap ℚ A (2 : ℚ)⁻¹ * 2) * (u ^ 2 * c)) := by ring
      _ = _ := by rw [htwo, one_mul]
  rw [hhalf]
  dsimp only [w]
  module

end Langlands.Algebra.HarishChandra.LieRootChart
