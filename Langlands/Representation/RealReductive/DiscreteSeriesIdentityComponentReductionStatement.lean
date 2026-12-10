import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.Representation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Comap

/-! # The discrete-series existence criterion on the identity component -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

/-- For compatible Haar measures, the compact Cartan criterion for a
square-integrable irreducible unitary representation is equivalent to the
criterion on the identity component. -/
def DiscreteSeriesIdentityComponentReductionStatement
    (R : RealReductiveGroup 𝔸 G) [BorelSpace G] : Prop :=
  let H := Subgroup.connectedComponentOfOne G
  ∀ [MeasurableSpace H] [BorelSpace H], ∀ (μ : Measure G), μ.IsHaarMeasure →
    let ν := μ.comap (Subtype.val : H → G)
    ν.IsHaarMeasure ∧
      (((∃ π : HilbertRepresentation.{v, w} G, π.IsIrreducible ∧ π.IsUnitary ∧
          ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ) ↔ R.HasCompactCartan) ↔
        ((∃ σ : HilbertRepresentation.{v, w} H, σ.IsIrreducible ∧ σ.IsUnitary ∧
          ∀ x y, MemLp (fun h => ⟪x, σ.action h y⟫_ℂ) 2 ν) ↔ R.identityComponent.HasCompactCartan))

end Langlands.RealReductive
