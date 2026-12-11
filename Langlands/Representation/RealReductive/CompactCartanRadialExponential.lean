import Langlands.Representation.RealReductive.CompactCartanCasimirExponential
import Langlands.Representation.RealReductive.CompactCartanSliceData
import Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange

noncomputable section

open Langlands.Algebra.LieCasimir Langlands.Archimedean Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private directional_translated_slice from Langlands.Representation.Archimedean.RightEnvelopingSlice

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- A compactly supported smooth test restricts to a smooth function on a translated Cartan. -/
theorem contDiff_cartanSlice_test (b : G) (f : R.smoothTestFunctions) :
    ContDiff ℝ ∞ (fun X : 𝔱 => (f : G → ℂ) (b * R.cartanSlice 𝔱 X)) :=
  contMDiff_iff_contDiff.mp (f.2.1.comp (contMDiff_const.mul (R.contMDiff_cartanSlice 𝔱)))

/-- On a translated Cartan, an enveloping generator in a real Cartan direction acts
by the corresponding constant directional derivative. -/
theorem envelopingTestAction_cartanDirection (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (f : R.smoothTestFunctions) (b : G) (X Y : 𝔱) :
    (R.envelopingTestAction (ι ((1 : ℂ) ⊗ₜ[ℝ] Y.val)) f : G → ℂ) (b * R.cartanSlice 𝔱 X) =
      fderiv ℝ (fun Z : 𝔱 => (f : G → ℂ) (b * R.cartanSlice 𝔱 Z)) X Y := by
  have h := R.testApply_envelopingTestAction_ι_tmul 1 Y.val f.2 (b * R.cartanSlice 𝔱 X)
  rw [R.testApply_of_mem _ f.2, one_smul] at h
  rw [h, ← R.sliceTangent_cartanSlice 𝔱 Y]
  exact (directional_translated_slice (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱)
    (R.cartanSlice_zero 𝔱) (R.cartanSlice_add 𝔱 h𝔱) b f X Y).symm

variable {J : Type w} [Fintype J] [DecidableEq J] (c : Module.Basis J ℝ 𝔱)

local notation "d" => LinearMap.BilinForm.dualBasis (RealReductiveGroup.realCartanTraceForm R 𝔱)
  (RealReductiveGroup.realCartanTraceForm_nondegenerate R ‹R.IsCartanSubalgebra 𝔱›) c

/-- The constant coefficient quadratic operator associated to the trace form on a real Cartan.
It is the contraction of the second differential with the inverse trace form. -/
def cartanTraceLaplacian (h𝔱 : R.IsCartanSubalgebra 𝔱) (f : 𝔱 → ℂ) (X : 𝔱) : ℂ :=
  ∑ i, fderiv ℝ (fun Y => fderiv ℝ f Y (d i)) X (c i)

/-- The quadratic part of the radial Casimir restricts to the constant coefficient
Cartan trace Laplacian. -/
theorem envelopingTestAction_compactCartanCasimir (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (f : R.smoothTestFunctions) (b : G) (X : 𝔱) :
    (R.envelopingTestAction (R.compactCartanCasimir h𝔱) f : G → ℂ) (b * R.cartanSlice 𝔱 X) =
      R.cartanTraceLaplacian c h𝔱 (fun Z : 𝔱 => (f : G → ℂ) (b * R.cartanSlice 𝔱 Z)) X := by
  rw [R.compactCartanCasimir_eq_sum_realTraceDual h𝔱 c, cartanTraceLaplacian]
  simp only [map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, Module.End.mul_apply, R.envelopingTestAction_cartanDirection h𝔱]
  have he : (fun Z => (R.envelopingTestAction (ι ((1 : ℂ) ⊗ₜ[ℝ] (d i).val)) f : G → ℂ)
      (b * R.cartanSlice 𝔱 Z)) =
      fun Z => fderiv ℝ (fun W => (f : G → ℂ) (b * R.cartanSlice 𝔱 W)) Z (d i) :=
    funext fun Z => R.envelopingTestAction_cartanDirection h𝔱 f b Z (d i)
  rw [he]

end Langlands.RealReductive.RealReductiveGroup
