import Langlands.Analysis.SumOfSquaresWordBounds
import Langlands.Representation.RealReductive.CartanTestWaveCovariance

/-!
# Derivative bounds for the Cartan sum of squares

The horizontal and compact orthonormal directions form a basis of the real
Lie algebra. Their skew-symmetric actions on the smooth test domain therefore
satisfy the commutator hypothesis for the sum-of-squares word estimates.
-/

noncomputable section

open Function Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

namespace CasimirForm

/-- The horizontal and compact directions, assembled into one real basis. -/
def sumOfSquaresBasis : Module.Basis B.SumOfSquaresIndex ℝ R.lieAlgebra :=
  (B.horizontalBasis.prod B.compactBasis).map
    (Submodule.prodEquivOfIsCompl B.horizontalSubspace R.realKAlgebra.toSubmodule
      B.isCompl_realKAlgebra_horizontalSubspace.symm)

theorem sumOfSquaresBasis_apply (i : B.SumOfSquaresIndex) :
    B.sumOfSquaresBasis i = B.sumOfSquaresDirection i := by
  cases i with
  | inl i =>
    simp only [sumOfSquaresBasis, Module.Basis.map_apply]
    change ((B.horizontalBasis.prod B.compactBasis (Sum.inl i)).1 : R.lieAlgebra) +
      ((B.horizontalBasis.prod B.compactBasis (Sum.inl i)).2 : R.lieAlgebra) = _
    simp [sumOfSquaresDirection]
  | inr i =>
    simp only [sumOfSquaresBasis, Module.Basis.map_apply]
    change ((B.horizontalBasis.prod B.compactBasis (Sum.inr i)).1 : R.lieAlgebra) +
      ((B.horizontalBasis.prod B.compactBasis (Sum.inr i)).2 : R.lieAlgebra) = _
    simp [sumOfSquaresDirection]

end CasimirForm

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular] [μ.IsOpenPosMeasure]

local notation "H" => Lp ℂ 2 μ
local notation "D" => LinearMap.range (R.smoothTestToL2 μ)
local notation "e" => R.smoothTestL2Equiv μ

variable (R)

/-- The enveloping algebra action on the image of the smooth tests in `L²`. -/
def envelopingTestL2Action : U →ₐ[ℂ] Module.End ℂ D :=
  ((e).conjAlgEquiv ℂ).toAlgHom.comp R.envelopingTestAction

theorem envelopingTestL2Action_smoothTestL2Equiv (u : U) (f : R.smoothTestFunctions) :
    R.envelopingTestL2Action μ u (e f) = e (R.envelopingTestAction u f) := by
  change e (R.envelopingTestAction u ((e).symm (e f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem envelopingTestL2Action_gen (Y : R.lieAlgebra) :
    R.envelopingTestL2Action μ (gen ((1 : ℂ) ⊗ₜ[ℝ] Y)) = R.invariantTestL2Derivative μ Y :=
  rfl

variable {R}

namespace CasimirForm

local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "P" => (1 - ∑ i, X i * X i)
local notation "P₀" => (1 - B.sumOfSquaresTestAction)

private theorem gen_mem_wordProductSpan (Y : R.lieAlgebra) :
    R.envelopingTestL2Action μ (gen ((1 : ℂ) ⊗ₜ[ℝ] Y)) ∈ wordProductSpan X 1 := by
  classical
  let T : R.lieAlgebra →ₗ[ℝ] Module.End ℂ D :=
    ((R.envelopingTestL2Action μ).toLinearMap.restrictScalars ℝ).comp
      (((gen).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1))
  change T Y ∈ _
  rw [← B.sumOfSquaresBasis.sum_repr Y, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, ← algebraMap_smul ℂ]
  apply Submodule.smul_mem
  change R.envelopingTestL2Action μ (gen ((1 : ℂ) ⊗ₜ[ℝ] B.sumOfSquaresBasis i)) ∈ _
  rw [envelopingTestL2Action_gen, B.sumOfSquaresBasis_apply]
  exact direction_mem_wordProductSpan X i

theorem sumOfSquaresTestDerivative_commutator_mem (i j : B.SumOfSquaresIndex) :
    X i * X j - X j * X i ∈ wordProductSpan X 1 := by
  let Y := B.sumOfSquaresDirection i
  let Z := B.sumOfSquaresDirection j
  have h := LieHom.map_lie gen ((1 : ℂ) ⊗ₜ[ℝ] Y) ((1 : ℂ) ⊗ₜ[ℝ] Z)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, LieRing.of_associative_ring_bracket] at h
  change R.invariantTestL2Derivative μ Y * R.invariantTestL2Derivative μ Z -
    R.invariantTestL2Derivative μ Z * R.invariantTestL2Derivative μ Y ∈ _
  rw [← envelopingTestL2Action_gen, ← envelopingTestL2Action_gen,
    ← map_mul (R.envelopingTestL2Action μ), ← map_mul (R.envelopingTestL2Action μ),
    ← map_sub (R.envelopingTestL2Action μ), ← h]
  exact B.gen_mem_wordProductSpan μ ⁅Y, Z⁆

theorem sub_sumOfSquaresTestDerivative_sq_smoothTestL2Equiv (f : R.smoothTestFunctions) :
    P (e f) = e (P₀ f) := by
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.one_apply, Module.End.mul_apply,
    B.sum_sumOfSquaresTestDerivative_smoothTestL2Equiv]
  exact ((e).map_sub _ _).symm

theorem pow_sub_sumOfSquaresTestDerivative_sq_smoothTestL2Equiv (m : ℕ)
    (f : R.smoothTestFunctions) : (P ^ m) (e f) = e ((P₀ ^ m) f) := by
  induction m with
  | zero => simp [Module.End.one_apply]
  | succ m ih =>
    simp only [pow_succ', Module.End.mul_apply, ih,
      B.sub_sumOfSquaresTestDerivative_sq_smoothTestL2Equiv]

variable [μ.IsMulRightInvariant]

/-- Each length of invariant derivative words admits a uniform bound in terms
of a power of the shifted Cartan sum of squares. -/
theorem wordNorm_sumOfSquaresTestDerivative_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R.smoothTestFunctions,
      wordNorm X m (e f) ≤ C * ‖R.smoothTestToL2 μ ((P₀ ^ m) f)‖ := by
  obtain ⟨C, hC, h⟩ := wordNorm_le_norm_pow X (B.sumOfSquaresTestDerivative_skew μ)
    (B.sumOfSquaresTestDerivative_commutator_mem μ) m
  exact ⟨C, hC, fun f => by simpa only [B.pow_sub_sumOfSquaresTestDerivative_sq_smoothTestL2Equiv,
    coe_smoothTestL2Equiv] using h (e f)⟩

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
