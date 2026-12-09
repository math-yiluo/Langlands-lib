import Langlands.Representation.RealReductive.DiscreteSeriesExistenceStatement
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersStatement

/-! # Reduction of the discrete-series infinitesimal-character clause -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The character theorem for irreducible admissible Fréchet representations implies
the infinitesimal-character clause of the discrete-series existence statement. -/
def DiscreteSeriesInfinitesimalCharacterReductionStatement : Prop :=
  IrreducibleAdmissibleCharactersStatement.{u, v, w} →
    ∀ (_hR : R.IsInnerType) (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ π : HilbertRepresentation.{v, w} G,
        (π.IsIrreducible ∧ IsDiscreteSeries R π μ ∧
          ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧
            ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x) →
        ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet))
          (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)),
          IsHarishChandraModuleOf R π.toFrechet ρ dπ ∧
            Langlands.Archimedean.HasInfinitesimalCharacter dπ

end Langlands.RealReductive
