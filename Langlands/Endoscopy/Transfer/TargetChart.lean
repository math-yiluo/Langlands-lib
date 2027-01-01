import Langlands.Endoscopy.Transfer.SliceTube

/-! # Chart geometry for auxiliary slices -/

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- The projected lower orbits need only meet a fixed neighborhood of
the identity. There is no restriction on the central coordinate. -/
def TargetChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y V : StableSpace F} (s : Slice Y.θ V.H),
    ∃ U ∈ 𝓝 (1 : rationalPoints V.H), ∀ B : TargetSlice Y V s,
      (∀ x ∈ B.W, ∃ m, V.E.project (V.S.action.act m x) ∈ U) → B.IsChart

end Langlands.Endoscopy.Transfer.Descent
