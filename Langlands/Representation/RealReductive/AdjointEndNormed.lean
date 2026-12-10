import Langlands.Representation.RealReductive.InnerType
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A normed algebra structure on the endomorphisms of a complex Lie algebra

Let `L` be a finite-dimensional complex vector space. This module puts on `Module.End ℂ L` a
complete normed `ℂ`-algebra structure (`AdjointEnd.normedRing`, `AdjointEnd.normedAlgebra`,
`AdjointEnd.completeSpace`) whose topology is, by definition, the module topology
`moduleTopology ℂ (Module.End ℂ L)` used in `Langlands.RealReductive.expAd`
(`normedRing_topology`). When `L` is also a real vector space with compatible scalars, it gives
the real normed algebra structure `AdjointEnd.normedAlgebraReal` and its normed space
`AdjointEnd.normedSpaceReal`, and `Module.End ℂ L` is finite-dimensional over `ℝ`
(`finiteDimensionalReal`).

These are definitions, not instances. A module using them installs them with
`attribute [local instance]`, and installs `normedSpaceReal` with a priority above Mathlib's
`NormedSpace.complexToReal`, so that the real scalar action is that of the algebra
`Module.End ℂ L` over `ℝ`.

The norm is the operator norm of the matrix of an endomorphism in the basis
`Module.finBasis ℂ L`, as in `Langlands.RealReductive.isUnit_exp_of_moduleTopology`.
-/

noncomputable section

set_option autoImplicit false

open Module

namespace Langlands.RealReductive.AdjointEnd

variable (L : Type*) [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]

/-- The matrix norm on `Module.End ℂ L`, with its own metric topology. -/
@[instance_reducible]
def matrixNormedRing : NormedRing (Module.End ℂ L) :=
  letI := Matrix.linftyOpNormedRing (n := Fin (finrank ℂ L)) (α := ℂ)
  NormedRing.induced (Module.End ℂ L) _ (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ L))
    (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ L)).injective

/-- The matrix norm is compatible with the complex scalars. -/
@[instance_reducible]
def matrixNormedAlgebra :
    @NormedAlgebra ℂ (Module.End ℂ L) _ (matrixNormedRing L).toSeminormedRing :=
  letI := Matrix.linftyOpNormedRing (n := Fin (finrank ℂ L)) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin (finrank ℂ L)) (α := ℂ)
  letI := matrixNormedRing L
  { (inferInstance : Algebra ℂ (Module.End ℂ L)) with
    norm_smul_le := fun r x => by
      show ‖LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ L) (r • x)‖ ≤
        ‖r‖ * ‖LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ L) x‖
      rw [map_smul]
      exact norm_smul_le r _ }

/-- The metric topology of the matrix norm is the module topology. -/
theorem moduleTopology_eq_matrix :
    moduleTopology ℂ (Module.End ℂ L) =
      (matrixNormedRing L).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let := matrixNormedRing L
  let := matrixNormedAlgebra L
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℂ) (E := Module.End ℂ L)
  exact (eq_moduleTopology ℂ (Module.End ℂ L)).symm

/-- **The normed ring structure on `Module.End ℂ L`**: the matrix norm, with its topology replaced
by the (equal) module topology. -/
@[instance_reducible]
def normedRing : NormedRing (Module.End ℂ L) :=
  { matrixNormedRing L with
    toMetricSpace := @MetricSpace.replaceTopology _ (moduleTopology ℂ (Module.End ℂ L))
      (matrixNormedRing L).toMetricSpace (moduleTopology_eq_matrix L) }

/-- **The normed complex algebra structure on `Module.End ℂ L`.** -/
@[instance_reducible]
def normedAlgebra : @NormedAlgebra ℂ (Module.End ℂ L) _ (normedRing L).toSeminormedRing :=
  letI := normedRing L
  { (inferInstance : Algebra ℂ (Module.End ℂ L)) with
    norm_smul_le := (matrixNormedAlgebra L).norm_smul_le }

theorem normedRing_topology :
    (normedRing L).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      moduleTopology ℂ (Module.End ℂ L) :=
  rfl

theorem completeSpace :
    @CompleteSpace (Module.End ℂ L) (normedRing L).toMetricSpace.toPseudoMetricSpace.toUniformSpace :=
  letI := normedRing L
  letI := normedAlgebra L
  FiniteDimensional.complete ℂ (Module.End ℂ L)

section Real

variable [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]

/-- **The normed real algebra structure on `Module.End ℂ L`**, for the real scalars of `L`. -/
@[instance_reducible]
def normedAlgebraReal : @NormedAlgebra ℝ (Module.End ℂ L) _ (normedRing L).toSeminormedRing :=
  letI := normedRing L
  letI := normedAlgebra L
  { (inferInstance : Algebra ℝ (Module.End ℂ L)) with
    norm_smul_le := fun r x => by
      have : r • x = (r : ℂ) • x := LinearMap.ext fun v => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply]
        exact (algebraMap_smul ℂ r (x v)).symm
      rw [this]
      refine (norm_smul_le (r : ℂ) x).trans ?_
      rw [Complex.norm_real] }

/-- The real normed space structure of `normedAlgebraReal`, to be installed with a priority above
`NormedSpace.complexToReal`. -/
@[instance_reducible]
def normedSpaceReal :
    letI := normedRing L
    NormedSpace ℝ (Module.End ℂ L) :=
  letI := normedRing L
  (normedAlgebraReal L).toNormedSpace

theorem finiteDimensionalReal : FiniteDimensional ℝ (Module.End ℂ L) :=
  Module.Finite.trans ℂ (Module.End ℂ L)

end Real

end Langlands.RealReductive.AdjointEnd
