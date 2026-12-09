import Langlands.Representation.Archimedean.RealGenericLargeReduction
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.ZeroReductive

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- Existence of an irreducible discrete series with continuous scalar `A_G`-action is
equivalent to the compact Cartan criterion on `⁰G`. Each such representation has an
infinitesimal character on its Harish-Chandra module for `G`. -/
def DiscreteSeriesExistenceStatement : Prop :=
  ∀ (hR : R.IsInnerType) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    let isDiscreteSeriesModuloSplit (π : HilbertRepresentation.{v, w} G) : Prop :=
      π.IsIrreducible ∧ IsDiscreteSeries R π μ ∧
        ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧
          ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x
    ((∃ π, isDiscreteSeriesModuloSplit π) ↔
      (R.zeroReductive hR).HasCompactCartan) ∧
    (∀ π, isDiscreteSeriesModuloSplit π →
      ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
        IsHarishChandraModuleOf R π.toFrechet ρ dπ ∧
          Langlands.Archimedean.HasInfinitesimalCharacter dπ)

end Langlands.RealReductive
