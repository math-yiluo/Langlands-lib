import Langlands.Algebra.LieCasimir
import Langlands.Representation.RealReductive.CartanRootCharacterDuality

/-! # The Casimir of the complexified trace form -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- Positivity after composing with the conjugated dagger implies nondegeneracy of the
complex trace form. -/
theorem complexTraceForm_nondegenerate : R.complexTraceForm.Nondegenerate := by
  have hleft (X : R.complexLieAlgebra) (hX : ∀ Z, R.complexTraceForm X Z = 0) : X = 0 := by
    by_contra hn
    exact R.complexTraceForm_complexDagger_ne_zero hn (hX (R.complexDagger X))
  exact ⟨hleft, fun Z hZ => hleft Z fun X => (R.complexTraceForm_comm Z X).trans (hZ X)⟩

/-- Invariance of the complexified trace form. -/
theorem complexTraceForm_invariant (X Y Z : R.complexLieAlgebra) :
    R.complexTraceForm ⁅X, Y⁆ Z = R.complexTraceForm X ⁅Y, Z⁆ := by
  have hskew : R.complexTraceForm ⁅Y, X⁆ Z = -R.complexTraceForm X ⁅Y, Z⁆ := by
    obtain ⟨U, V, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul Y
    rw [show Complex.I ⊗ₜ[ℝ] V = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] V) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [add_lie, add_lie, smul_lie (R := ℂ) Complex.I ((1 : ℂ) ⊗ₜ[ℝ] V) X,
      smul_lie (R := ℂ) Complex.I ((1 : ℂ) ⊗ₜ[ℝ] V) Z]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      R.complexTraceForm_lie_left, smul_neg, neg_add]
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hskew, neg_neg]

/-- The central Casimir for the complexification of the real trace form. -/
def traceCasimir : R.envelopingCenter :=
  Langlands.Algebra.LieCasimir.centralCasimir R.complexTraceForm R.complexTraceForm_nondegenerate
    R.complexTraceForm_invariant

end Langlands.RealReductive.RealReductiveGroup
