import Langlands.Endoscopy.Classification.AubertPrincipalGeometry
import Langlands.Endoscopy.Classification.LocalReferenceProducts
import Langlands.Endoscopy.Classification.OrderedMatching
import Langlands.Endoscopy.Classification.OrderedPartition
import Langlands.Endoscopy.Classification.OrderedRestriction
import Langlands.Endoscopy.Classification.SwapCoordinates
import Langlands.Endoscopy.Classification.SwapDiscriminant

/-! # The two virtual transfer comparisons at one co-tempered key -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open PacketTable PacketTable.AubertFamily CoTempered SimultaneousTransfer
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b d l t z j k m

/-- At the zero component the ordinary cuts of the ordered diagram are also
the ordinary cuts in the twisted principal diagram. Both transfers start
from the character identities at the exchanged tempered parameter. -/
def AubertComparisonsStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (K : Option (Quadratic W)) (n : ℕ) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ) {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {P : StarPlace.{t,u} W},
    let B := L.table K
    let D := L.transfer K
    ∀ (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
      (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D (U.source x h c).swap H)
      (M : B.Models) (Z : ∀ s, D.OrderedCuts x s)
      (e : ∀ s, (Z s).rows.Relabel (D.packetRows x s))
      (S : StarFieldModels P B) (_ : PacketCoordinates B),
    U.J = B.duality M →
    (∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    (∀ s, D.InnerKinds x s) →
    (∀ s, M.Induction x s (Z s).ambient ∧
      M.Induction (D.choice x s).pos.key 0 (Z s).pos ∧
      M.Induction (D.choice x s).neg.key 0 (Z s).neg) →
    Y.PrincipalGeometry F (Z 0) (e 0) →
    (∀ s, ∃ (X : SourceSpace F) (V : StableSpace F) (q : LocalMatching X V)
      (C : (Z s).GroupChart q), ∀ i j, ∃ (p : Regular V.φ) (a : ℂ), ∀ t,
        (Z s).grid (Transfers.OrderedCuts.pair t) i j = a * V.tests.orbital p (C.target t)) →
    (∀ s, (Z s).LeviCharts.{u,v,w,i,g,r,o,a,b,z} F) →
    (∀ s, ∃ R : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,j,k,m} D x s, R.ProductTests) →
    (∀ s, (Z s).Restriction F) → (∀ s p, (Z s).ClassDescent p F) →
    B.CommonTwist S.rep → D.CatalogChoices S.rep (U.source x h c).swap →
    (∀ s, (Z s).OriginalRows (U.source x h c).swap) →
    D.ECR1 (U.source x h c).swap.original → D.ECR2 (U.source x h c).swap.original →
    ∃ cl : Closed (n := n) D x, U.Principal D x h c Y.cuts ∧ U.Endoscopic D x h c cl

end Langlands.Endoscopy.Classification
