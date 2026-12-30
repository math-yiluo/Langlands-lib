import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs

/-! # The conull geometric locus for twisted Weyl vanishing -/

open AlgebraicGeometry MeasureTheory
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- Almost every rational point in the given twisted chart admits a strongly regular model. -/
def RegularConull : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    ∀ᵐ p ∂M.D.dg, Nonempty (RegularModel M.α p)

/-- Sufficiency of conullness for the integral vanishing implication. -/
def WeylOfRegularConull : Prop := RegularConull → Weyl

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
