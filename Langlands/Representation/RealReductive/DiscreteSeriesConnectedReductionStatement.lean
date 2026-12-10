import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.CompactCentreTempered
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesExistenceStatement

/-! # Reduction of the discrete-series criterion to a connected semisimple group -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The full discrete-series existence statement follows from coefficient transfer to
the norm-one group, the compact-centre product of its identity component, and the
existence criterion on that component's connected semisimple derived group. -/
def DiscreteSeriesConnectedReductionStatement : Prop :=
  CompactCentreTemperedStatement.{u, v, w} →
  (∀ (hR : R.IsInnerType),
    CompactCentreDerivedProductStatement (R.zeroReductive hR).identityComponent) →
  (∀ D : RealReductiveGroup 𝔸 (commutator (Subgroup.connectedComponentOfOne R.zeroGroup)),
    SemisimpleDiscreteSeriesExistenceStatement.{u, v, w} D) →
  DiscreteSeriesExistenceStatement.{u, v, w} R

end Langlands.RealReductive
