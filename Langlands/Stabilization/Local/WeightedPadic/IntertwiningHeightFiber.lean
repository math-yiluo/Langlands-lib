import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

/-! # Compact height fibers in a standard intertwining integral -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer StandardChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe v

/-- For parabolics with common twisted Levi, each twisted Iwasawa height
cuts out a compact subset of the radical quotient. -/
def IntertwiningHeightFiberStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (L Q : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ),
    CommonLevi L Q → ∀ (k : Q.L.chart.K) (x : Λ),
      IsCompact {q : RadQuotient L Q | qHeight L e Q k.val q = x}

#check IntertwiningHeightFiberStatement

end Langlands.Stabilization.Local.WeightedPadic
