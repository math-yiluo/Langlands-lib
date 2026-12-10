import Langlands.Representation.RealReductive.HarishChandraTwistIntertwiningStatement
import Langlands.Representation.RealReductive.SmoothVectorsLie

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Restriction to compact elements and differentiation on exponential curves
give the two Harish-Chandra intertwining identities. -/
theorem harishChandraTwistIntertwining : HarishChandraTwistIntertwiningStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R θ θK D₀ D hθK hθexp hD π ρ dπ hπ A AK hA hAK
  constructor
  · intro k x
    apply Subtype.ext
    rw [hAK, hπ.1, hπ.1, hAK, hθK, hA]
  · have hReal (X : R.lieAlgebra) (x : harishChandraSpace R π) :
        AK (dπ (D ((1 : ℂ) ⊗ₜ[ℝ] X)) x) = dπ ((1 : ℂ) ⊗ₜ[ℝ] X) (AK x) := by
      apply Subtype.ext
      rw [hD, hAK, hπ.2.1, hπ.2.1, hAK]
      have hx := hasLieDerivativeFrechet_of_mem
        ((mem_harishChandraSpace_iff R π x).mp x.property).2 (D₀ X)
      have h := (A.continuous.tendsto _).comp hx
      have h' : HasLieDerivativeFrechet R π X (A x)
          (A (lieDerivativeFrechet R π (D₀ X) x)) := by
        refine h.congr fun t => ?_
        simp only [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub]
        rw [← map_smul D₀, ← hθexp, hA]
      exact h'.lieDerivativeFrechet_eq.symm
    intro Y x
    induction Y using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hz, map_smul, LinearMap.smul_apply, hReal]
    | add Y Z hY hZ =>
      simp only [map_add, LinearMap.add_apply, hY, hZ]

end Langlands.RealReductive
