import Langlands.Endoscopy.Classification.OrderedConnected
import Langlands.Endoscopy.Classification.OrderedOrthogonal
import Langlands.Endoscopy.Classification.OrderedPartition
import Langlands.Endoscopy.Classification.OrderedRestriction
import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.AubertMeasuredLevis
import Langlands.Endoscopy.Classification.LocalReferenceProducts
import Langlands.Endoscopy.Classification.SwapDescent

/-! # Ordered endoscopy with geometric operators and measured orbital matching -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet PacketTable
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a l z j k m

/-- Standard parabolics for the geometric model on the selected component. -/
def PacketTable.GeometricOperators.ComponentCuts
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K}
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : B.GeometricOperators.{u,v,w,i,g,r,o,g} F)
    (x : Key K) (s : A (B.P x).I) {P : Type}
    (C : LocalGroup.Cuts.{g,max (g+1) r} (B.group x) (B.acting x s) P) : Prop :=
  (∀ h : B.C.kind (B.P x).group ≠ .evenO,
    (T.chart _ h).StandardCuts (T.equiv _ h) C) ∧
  (∀ h : B.C.kind (B.P x).group = .evenO, T.OrthogonalCuts x s h C)

/-- Ordered transfer of arbitrary finite virtual characters at all representatives,
on the given tests and also after component-index rescaling. -/
def OrderedRealizationStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,max (g+1) r,o,a} W)
    (K : Option (Quadratic W)) (n : ℕ) (x : Key K), x.G.degree ≤ n → x.G.CoTempered x.ψ →
    let B := L.table K
    ∀ (U : B.AubertFamily.{u,v,w,i,g,max (g+1) r,o,l} n)
      (T : B.GeometricOperators.{u,v,w,i,g,r,o,g} F)
      {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}} (Q : Orbital.Atlas F D),
    L.transfer K = Q.table → U.J = B.duality T.operators.models →
    (∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    let R := Q.table.row
    ∀ Z : ∀ s, R.OrderedCuts x s,
    (∀ s, R.InnerKinds x s) →
    (∀ s, (Z s).rows.Relabel (R.packetRows x s)) →
    (∀ s, T.ComponentCuts x s (Z s).ambient ∧
      T.ComponentCuts (R.choice x s).pos.key 0 (Z s).pos ∧
      T.ComponentCuts (R.choice x s).neg.key 0 (Z s).neg) →
    (∀ s, Q.MeasuredRows (Z s)) →
    (∀ s p t, Orbital.LeviRows.{g,g,z} F ((Z s).leviOrbits p t)) →
    (∀ s, ∃ C : Transfers.ReferenceChart.{u,v,w,i,g,max (g+1) r,o,a,j,k,m} R x s,
      C.ProductTests) →
    (∀ s, (Z s).Restriction F) → (∀ s p, (Z s).ClassDescent p F) →
    (∀ s, (L.transfer K).EndoscopicAubert x U.J s) ∧
      ∀ s, (L.transfer K).row.EndoscopicAubert x U.J s

end Langlands.Endoscopy.Classification
