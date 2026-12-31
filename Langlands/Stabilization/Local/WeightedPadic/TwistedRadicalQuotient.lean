import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining

/-! # Twisted Levi action on the quotient of two parabolic radicals -/

open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The inverse twisted adjoint action followed by right translation on the left
quotient of the target radical scales the Weil measure by the ratio of half moduli. -/
def TwistedRadicalQuotientStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (P Q : SourceLevi X M), P.L.levi ≫ P.L.incl = Q.L.levi ≫ Q.L.incl →
    P.L.chart.j = Q.L.chart.j → ∀ (ν₀ : RadicalMeasure P Q) (m : rationalPoints M.G)
      (u : Q.L.chart.U),
    let H := P.L.chart.U.subgroupOf Q.L.chart.U
    ∃ b : LeftQuotient H ≃ᵐ LeftQuotient H,
      (∀ w : Q.L.chart.U, b (leftQuotientMap H w) =
        leftQuotientMap H ((Q.L.chart.adU m).symm w * u)) ∧
      ν₀.ν.map b = (Q.L.chart.root m / P.L.chart.root m) • ν₀.ν

#check TwistedRadicalQuotientStatement

end Langlands.Stabilization.Local.WeightedPadic
