import Langlands.Geometry.Metric.PositiveMatrixSubgroupCone
import Langlands.Representation.RealReductive.PolarFactors

/-! # The complete positive cone of a linear real reductive group -/

noncomputable section

open Langlands.Geometry.Metric

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The positive definite elements of the regular matrix realization of the group. -/
abbrev PositiveCone := PositiveMatrix.SubgroupCone R.matrixRealization.range

private theorem star_mem_matrixRealization_range ⦃g⦄ (hg : g ∈ R.matrixRealization.range) :
    star g ∈ R.matrixRealization.range := by
  obtain ⟨g, rfl⟩ := hg
  exact R.exists_matrixRealization_eq_star g

private theorem power_mem_matrixRealization_range (A : R.PositiveCone) (t : ℝ) :
    (PositiveMatrix.power A.val t).unit ∈ R.matrixRealization.range :=
  R.positivePower_mem_range A.property A.val.posDef t

instance positiveConeCompleteSpace : CompleteSpace R.PositiveCone :=
  PositiveMatrix.SubgroupCone.completeSpace R.isClosedEmbedding_matrixRealization.isClosed_range

/-- The positive cone satisfies the semi-parallelogram law. -/
theorem positiveCone_isNonpositivelyCurved : KP.IsNonpositivelyCurved R.PositiveCone :=
  PositiveMatrix.SubgroupCone.isNonpositivelyCurved
    R.star_mem_matrixRealization_range R.power_mem_matrixRealization_range

/-- Congruence by the regular matrix realization defines the group action. -/
instance positiveConeMulAction : MulAction G R.PositiveCone :=
  letI := PositiveMatrix.SubgroupCone.mulAction R.star_mem_matrixRealization_range
  MulAction.compHom _ R.matrixRealization.rangeRestrict

@[simp] theorem positiveCone_smul_unit (g : G) (A : R.PositiveCone) :
    (g • A).val.unit = R.matrixRealization g * A.val.unit * star (R.matrixRealization g) := rfl

/-- The congruence action of the reductive group on its positive cone is isometric. -/
theorem positiveCone_isometry_smul (g : G) :
    Isometry (fun A : R.PositiveCone => g • A) :=
  PositiveMatrix.SubgroupCone.isometry_congr R.star_mem_matrixRealization_range
    (R.matrixRealization.rangeRestrict g)

/-- In the regular matrix realization, the cone consists of the products `g * star g`. -/
theorem positiveCone_range_unit :
    Set.range (fun A : R.PositiveCone => A.val.unit) =
      Set.range (fun g : G => R.matrixRealization g * star (R.matrixRealization g)) := by
  rw [PositiveMatrix.SubgroupCone.range_unit_eq
    R.star_mem_matrixRealization_range R.power_mem_matrixRealization_range]
  ext M
  constructor
  · rintro ⟨⟨_, ⟨g, rfl⟩⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨R.matrixRealization.rangeRestrict g, rfl⟩

end Langlands.RealReductive.RealReductiveGroup
