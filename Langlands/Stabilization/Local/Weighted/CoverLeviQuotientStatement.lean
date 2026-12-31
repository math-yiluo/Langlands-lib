import Langlands.Stabilization.Local.Weighted.CoverFibersStatement

/-! # Representatives in the Levi for a central covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M N : SourceSpace F}

/-- The point square, central factor and inverse-image condition for a Levi chart. -/
structure LeviSquare (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) : Prop where
  square : ∀ x, C.proj (K.L.chart.i x) = L.L.chart.i (D.proj x)
  center : D.Z.map L.L.chart.i.toMonoidHom = C.Z
  preimage : ∀ x, C.proj x ∈ L.L.chart.i.toMonoidHom.range →
    x ∈ K.L.chart.i.toMonoidHom.range

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.2, the bijection of the two rational quotients and a simultaneous
system of representatives in the Levi. -/
def CoverLeviQuotientLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviSquare D L K → C.fullImage.Normal →
    D.fullImage = C.fullImage.comap L.L.chart.i.toMonoidHom ∧
    (∀ g, ∃ m, g * (L.L.chart.i m)⁻¹ ∈ C.fullImage) ∧
    (∃ e : LeftQuotient D.fullImage ≃ LeftQuotient C.fullImage,
      ∀ m, e (leftQuotientMap D.fullImage m) = leftQuotientMap C.fullImage (L.L.chart.i m)) ∧
    ((∃ U, C.Representatives U) → ∃ V, D.Representatives V) ∧
    (∀ V, D.Representatives V →
      C.Representatives (V.map ⟨L.L.chart.i,L.L.chart.inj⟩))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.LeviSquare
#check Langlands.Stabilization.Local.Weighted.CoverLeviQuotientLaws

end Langlands.Stabilization.Local.Weighted
