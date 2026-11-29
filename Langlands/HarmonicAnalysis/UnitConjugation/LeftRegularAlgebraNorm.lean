import Langlands.HarmonicAnalysis.UnitConjugation.AlgebraIntertwinerDescent
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # A compatible ultrametric norm from the left regular representation -/

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace Langlands.HarmonicAnalysis.UnitConjugation

open HarishChandraSchwartz Matrix Module

universe u v w

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  {A : Type v} [Ring A] [Algebra F A] {I : Type w} [Fintype I] [DecidableEq I]

private abbrev matrixEntryNormedRing : NormedRing (Matrix I I F) where
  __ := Matrix.normedAddCommGroup
  __ := (inferInstance : Ring (Matrix I I F))
  norm_mul_le a b := by
    rw [Matrix.norm_le_iff (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
    intro i j
    rw [Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    intro k _
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm a)
      (Matrix.norm_entry_le_entrywise_sup_norm b) (norm_nonneg _) (norm_nonneg _)

private abbrev pullbackNormedRing (b : Basis I F A) : NormedRing A :=
  letI := matrixEntryNormedRing (F := F) (I := I)
  NormedRing.induced A (Matrix I I F) (leftRegularMatrix b)
    ((LinearMap.toMatrixAlgEquiv b).injective.comp (Algebra.lmul_injective (R := F)))

private abbrev pullbackNormedAlgebra (b : Basis I F A) :
    letI := pullbackNormedRing b
    NormedAlgebra F A := by
  letI := pullbackNormedRing b
  exact
    { (inferInstance : Algebra F A) with
      norm_smul_le := fun c x => by
        change ‖leftRegularMatrix b (c • x)‖ ≤ ‖c‖ * ‖leftRegularMatrix b x‖
        rw [map_smul, norm_smul] }

private theorem pullback_topology [CompleteSpace F] (b : Basis I F A) :
    (pullbackNormedRing b).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      moduleTopology F A := by
  let := pullbackNormedRing b
  let := pullbackNormedAlgebra b
  have : FiniteDimensional F A := Module.Finite.of_basis b
  have : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  exact eq_moduleTopology F A

variable [CompleteSpace F] [T : TopologicalSpace A] [IsModuleTopology F A]

/-- The norm pulled back from the entrywise norm of the left regular matrix, with
the given module topology on the algebra. -/
@[instance_reducible] def leftRegularNormedRing (b : Basis I F A) : NormedRing A :=
  let N := pullbackNormedRing b
  have hT : T = N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    (eq_moduleTopology F A).trans (pullback_topology b).symm
  letI : MetricSpace A := N.toMetricSpace.replaceTopology hT
  { (inferInstance : Ring A) with
    norm := N.norm
    dist_eq := N.dist_eq
    norm_mul_le := N.norm_mul_le }

/-- The original scalar action is compatible with the left regular norm. -/
@[instance_reducible] def leftRegularNormedAlgebra (b : Basis I F A) :
    letI := leftRegularNormedRing b
    NormedAlgebra F A := by
  letI := leftRegularNormedRing b
  exact
    { (inferInstance : Algebra F A) with
      norm_smul_le := fun c x => by
        change ‖leftRegularMatrix b (c • x)‖ ≤ ‖c‖ * ‖leftRegularMatrix b x‖
        rw [map_smul, norm_smul] }

theorem leftRegularNormedRing_ultrametric (b : Basis I F A) :
    letI := leftRegularNormedRing b
    IsUltrametricDist A := by
  let := leftRegularNormedRing b
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  change ‖leftRegularMatrix b (x + y)‖ ≤ max ‖leftRegularMatrix b x‖ ‖leftRegularMatrix b y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max (fun i j => leftRegularMatrix b x i j)
    (fun i j => leftRegularMatrix b y i j)

/-- The left regular algebra norm of a unit and its inverse are bounded by
the size of the left regular unit matrix. -/
def LeftRegularAlgebraNormStatement (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] (A : Type v) [Ring A] [Algebra F A] [TopologicalSpace A] [IsModuleTopology F A]
    {I : Type w} [Fintype I] [DecidableEq I] [Nonempty I] (b : Basis I F A) : Prop :=
  let := leftRegularNormedRing b
  ∀ g : Aˣ, max ‖(g : A)‖ ‖((g⁻¹ : Aˣ) : A)‖ = glNorm (leftRegularUnitMatrix b g)

theorem leftRegularAlgebraNorm [Nonempty I] (b : Basis I F A) :
    LeftRegularAlgebraNormStatement F A b := by
  let := leftRegularNormedRing b
  have h (m : Matrix I I F) : ‖m‖ = entryNorm m := by
    apply le_antisymm
    · exact (Matrix.norm_le_iff (entryNorm_nonneg m)).mpr (norm_le_entryNorm m)
    · exact entryNorm_le fun i j => Matrix.norm_entry_le_entrywise_sup_norm m
  intro g
  change max ‖leftRegularMatrix b (g : A)‖ ‖leftRegularMatrix b ((g⁻¹ : Aˣ) : A)‖ = _
  simp only [h]
  rfl

end Langlands.HarmonicAnalysis.UnitConjugation
