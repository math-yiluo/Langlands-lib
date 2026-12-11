import Langlands.Representation.RealReductive.ComplexTraceCasimir
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

noncomputable section

open Langlands.Algebra.LieCasimir Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- The trace Casimir with each nonfixed basis term replaced by a scalar multiple of the
bracket with its trace-dual vector. The scalar uses the eigenvalue in the adjoint basis. -/
def traceCasimirRadialRepresentative {J : Type i} [Fintype J]
    (b : Module.Basis J ℂ R.complexLieAlgebra) (t : J → ℂ) : U := by
  classical
  let d := R.complexTraceForm.dualBasis R.complexTraceForm_nondegenerate b
  exact ∑ j, if t j = 1 then ι (b j) * ι (d j) else (t j / (t j - 1)) • ι ⁅b j, d j⁆

/-- The exponential chart identifies the tangent and defining complex adjoint actions. -/
theorem complexChartLieHom_complexAdjoint (g : G) (X : R.complexLieAlgebra) :
    R.complexChartLieHom (R.complexAdjoint g X) =
      complexGroupAdjoint I g (R.complexChartLieHom X) := by
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
    rw [R.complexAdjoint_tmul]
    change c ⊗ₜ[ℝ] (R.adjoint g Y) = c ⊗ₜ[ℝ] (groupTangentConjugation I g Y)
    rw [R.groupTangentConjugation_eq_adjoint]
    rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

/-- Evaluation of right derivatives of a locally conjugation-invariant test is twisted cyclic
on the defining enveloping algebra, with twist given by the defining adjoint action. -/
theorem envelopingTestAction_twisted (g : G) (f : R.smoothTestFunctions)
    (hf : IsConjugationInvariantNear (f : G → ℂ) g)
    (X : R.complexLieAlgebra) (z : U) :
    (R.envelopingTestAction (ι X * z) f : G → ℂ) g =
      (R.envelopingTestAction (z * ι (R.complexAdjoint g X)) f : G → ℂ) g := by
  let := R.t2Space
  let j := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp R.complexChartLieHom)
  change rightEnvelopingEvaluation g f (j (ι X * z)) =
    rightEnvelopingEvaluation g f (j (z * ι (R.complexAdjoint g X)))
  simp only [map_mul, j, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
    R.complexChartLieHom_complexAdjoint]
  exact harishChandraRadialConjugationTrace g f hf (R.complexChartLieHom X) (j z)

/-- At a point with an adjoint eigenbasis, the trace Casimir has the same value as its
radial representative on every conjugation-invariant test germ. -/
theorem envelopingTestAction_traceCasimir_eq_radialRepresentative {J : Type i} [Fintype J]
    (g : G) (f : R.smoothTestFunctions) (hf : IsConjugationInvariantNear (f : G → ℂ) g)
    (b : Module.Basis J ℂ R.complexLieAlgebra) (t : J → ℂ)
    (ht : ∀ j, R.complexAdjoint g (b j) = t j • b j) :
    (R.envelopingTestAction R.traceCasimir.val f : G → ℂ) g =
      (R.envelopingTestAction (R.traceCasimirRadialRepresentative b t) f : G → ℂ) g := by
  classical
  let F : U →ₗ[ℂ] ℂ :=
    { toFun := fun z => (R.envelopingTestAction z f : G → ℂ) g
      map_add' := by simp
      map_smul' := by simp }
  change F R.traceCasimir.val = F (R.traceCasimirRadialRepresentative b t)
  rw [traceCasimir, centralCasimir_eq_sum _ _ _ b, traceCasimirRadialRepresentative, map_sum,
    map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : t j = 1
  · rw [ite_eq_left hj]
  rw [ite_eq_right hj]
  let x := b j
  let y := R.complexTraceForm.dualBasis R.complexTraceForm_nondegenerate b j
  change F (ι x * ι y) = F ((t j / (t j - 1)) • ι ⁅x, y⁆)
  have hcycle : F (ι x * ι y) = F (ι y * ι (R.complexAdjoint g x)) :=
    R.envelopingTestAction_twisted g f hf x (ι y)
  rw [show R.complexAdjoint g x = t j • x from ht j, map_smul, mul_smul_comm,
    map_smul, smul_eq_mul] at hcycle
  have hbr : F (ι ⁅x, y⁆) = F (ι x * ι y) - F (ι y * ι x) := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub]
  rw [map_smul, smul_eq_mul, hbr, hcycle]
  field_simp

end Langlands.RealReductive.RealReductiveGroup
