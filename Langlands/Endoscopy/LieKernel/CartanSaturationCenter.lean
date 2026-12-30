import Langlands.Endoscopy.LieKernel.CartanSaturationNilpotent

/-! # Removing the centre in the Cartan saturation estimate -/

namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open MeasureTheory LieAlgebra Module

universe u v

/-- The compact saturation estimate for a fixed algebra. -/
def CompactBound (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (L : Type v) [LieRing L] [LieAlgebra F L]
    [TopologicalSpace L] [MeasurableSpace L] : Prop :=
  ∀ (T : Submodule F L), (∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0) →
    ∀ (μ : Measure L) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure]
      (K : Set L), IsCompact K → Bound T μ ν K

/-- For an algebra with central radical and nonzero centre, the compact estimate
follows from that for Killing algebras of strictly smaller dimension. -/
def CenterDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [HasCentralRadical F L] [TopologicalSpace L] [IsModuleTopology F L]
    [MeasurableSpace L] [BorelSpace L], LieAlgebra.center F L ≠ ⊥ →
    (∀ {D : Type v} [LieRing D] [LieAlgebra F D] [FiniteDimensional F D]
      [IsKilling F D] [TopologicalSpace D] [IsModuleTopology F D]
      [MeasurableSpace D] [BorelSpace D], finrank F D < finrank F L → CompactBound F D) →
    CompactBound F L

end Langlands.Endoscopy.LieKernel.CartanSaturation
