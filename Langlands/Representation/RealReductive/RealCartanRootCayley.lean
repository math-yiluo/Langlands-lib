import Langlands.Representation.RealReductive.RealCartanRootTriple
import Langlands.Representation.RealReductive.NoncompactCartanRootCayley

/-! # The inverse Cayley rotation at a real Cartan root -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

open private expAd_apply_of_lie_eq_smul expAd_smul_rotation
  from Langlands.Representation.RealReductive.NoncompactCartanRootCayley

namespace RealReductiveGroup.RealCartanRootTriple

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

/-- The compact real direction of the inverse Cayley transform, `E - F`. -/
def compactDirection : R.lieAlgebra := P.positive - R.daggerLie P.positive

@[simp] theorem daggerLie_compactDirection :
    R.daggerLie P.compactDirection = -P.compactDirection := by
  rw [compactDirection, map_sub, R.daggerLie_daggerLie, neg_sub]

@[simp] theorem daggerLie_coroot :
    R.daggerLie (P.coroot : R.lieAlgebra) = P.coroot := by
  rw [← P.bracket, R.daggerLie_lie, R.daggerLie_daggerLie]

/-- The rotation generator `i(E + F)/2` of a normalized real root triple. -/
def rotationGenerator : R.complexLieAlgebra :=
  (Complex.I / 2) ⊗ₜ[ℝ] (P.positive + R.daggerLie P.positive)

/-- The inverse Cayley rotation in the complex hull at angle `t`. -/
def rotation (t : ℂ) : (ℂ ⊗[ℝ] A)ˣ := R.complexExp (t • P.rotationGenerator)

theorem rotation_mem_complexHull (t : ℂ) : P.rotation t ∈ R.complexHull :=
  R.complexExp_mem_complexHull _

private theorem lie_sum_cartan (Z : h) :
    ⁅P.positive + R.daggerLie P.positive, (Z : R.lieAlgebra)⁆ =
      -(α Z).re • P.compactDirection := by
  rw [← lie_skew, lie_add, P.positive_bracket, P.negative_bracket,
    neg_smul, ← sub_eq_add_neg, ← smul_sub, ← neg_smul, compactDirection]

private theorem lie_sum_compactDirection :
    ⁅P.positive + R.daggerLie P.positive, P.compactDirection⁆ =
      -(2 : ℝ) • (P.coroot : R.lieAlgebra) := by
  rw [compactDirection, add_lie, lie_sub, lie_sub, lie_self, lie_self,
    ← lie_skew (R.daggerLie P.positive) P.positive, P.bracket]
  module

private theorem lie_rotationGenerator_cartan (Z : h) :
    ⁅P.rotationGenerator, (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)⁆ =
      ((α Z).re / 2 : ℂ) • ((-Complex.I) ⊗ₜ[ℝ] P.compactDirection) := by
  rw [rotationGenerator, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
    P.lie_sum_cartan, TensorProduct.tmul_smul]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, Complex.real_smul]
  congr 1
  push_cast
  ring

private theorem lie_rotationGenerator_compactDirection :
    ⁅P.rotationGenerator, (-Complex.I) ⊗ₜ[ℝ] P.compactDirection⁆ =
      -((1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)) := by
  rw [rotationGenerator, LieAlgebra.ExtendScalars.bracket_tmul,
    P.lie_sum_compactDirection, TensorProduct.tmul_smul, ← TensorProduct.neg_tmul,
    TensorProduct.smul_tmul', Complex.real_smul]
  congr 1
  push_cast
  linear_combination Complex.I_mul_I

/-- Rotation fixes the kernel of the real root and rotates the coroot toward
`-i(E - F)` in the complexified Lie algebra. -/
theorem expAd_rotation_apply (t : ℂ) (Z : h) :
    let H : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)
    let Y : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
    let J : R.complexLieAlgebra := (-Complex.I) ⊗ₜ[ℝ] P.compactDirection
    let a : ℂ := (α Z).re / 2
    expAd R.complexLieAlgebra (t • P.rotationGenerator) Y =
      Y - a • H + a • (Complex.cos t • H + Complex.sin t • J) := by
  let H : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)
  let Y : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
  let J : R.complexLieAlgebra := (-Complex.I) ⊗ₜ[ℝ] P.compactDirection
  let a : ℂ := (α Z).re / 2
  have hZH : ⁅P.rotationGenerator, H⁆ = J := by
    dsimp only [H, J]
    rw [P.lie_rotationGenerator_cartan, P.coroot_value]
    norm_num
  have hfix : ⁅t • P.rotationGenerator, Y - a • H⁆ = (0 : ℂ) • (Y - a • H) := by
    rw [smul_lie t P.rotationGenerator (Y - a • H), lie_sub P.rotationGenerator Y (a • H),
      lie_smul a P.rotationGenerator H, P.lie_rotationGenerator_cartan Z, hZH]
    change t • (a • J - a • J) = _
    rw [sub_self, smul_zero, zero_smul]
  change expAd R.complexLieAlgebra (t • P.rotationGenerator) Y =
    Y - a • H + a • (Complex.cos t • H + Complex.sin t • J)
  calc
    _ = expAd R.complexLieAlgebra (t • P.rotationGenerator) (Y - a • H) +
        a • expAd R.complexLieAlgebra (t • P.rotationGenerator) H := by
      rw [← map_smul, ← map_add, sub_add_cancel]
    _ = _ := by
      rw [expAd_apply_of_lie_eq_smul hfix, Complex.exp_zero, one_smul,
        expAd_smul_rotation hZH P.lie_rotationGenerator_compactDirection t]

/-- At the inverse Cayley quarter-turn, the Cartan kernel stays fixed and the
coroot goes to `-i` times the compact direction. -/
theorem expAd_quarterTurn_apply (Z : h) :
    expAd R.complexLieAlgebra ((Real.pi / 2 : ℂ) • P.rotationGenerator)
        ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) =
      (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra) -
        ((α Z).re / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)) +
        ((α Z).re / 2 : ℂ) • ((-Complex.I) ⊗ₜ[ℝ] P.compactDirection) := by
  simpa only [Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_smul, one_smul, zero_add]
    using P.expAd_rotation_apply (Real.pi / 2) Z

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
