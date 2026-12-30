import Langlands.Endoscopy.LieKernel.CartanSaturationChart

/-! # Descent to a smaller Lie algebra at points with nonnilpotent adjoint -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open MeasureTheory LieAlgebra Filter
open scoped _root_.Topology

universe u v

/-- Local control at all points with nonnilpotent adjoint, given transverse charts
and compact bounds for all smaller Lie algebras with central radical. -/
def NonNilpotentStatement : Prop :=
  ChartStatement.{u,v} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [IsKilling F L] [TopologicalSpace L] [IsModuleTopology F L]
    [MeasurableSpace L] [BorelSpace L],
    (∀ {H : Type v} [LieRing H] [LieAlgebra F H] [FiniteDimensional F H]
      [HasCentralRadical F H] [TopologicalSpace H] [IsModuleTopology F H]
      [MeasurableSpace H] [BorelSpace H], Module.finrank F H < Module.finrank F L →
      ∀ (S : Submodule F H), (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) →
      ∀ (σ : Measure H) [σ.IsAddHaarMeasure] (τ : Measure S) [τ.IsAddHaarMeasure]
        (D : Set H), IsCompact D → Bound S σ τ D) →
    ∀ (T : Submodule F L), (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0) →
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure]
      (z : L), ¬ IsNilpotent (ad F L z) → ∃ K ∈ 𝓝 z, Bound T μ ν K

end Langlands.Endoscopy.LieKernel.CartanSaturation
