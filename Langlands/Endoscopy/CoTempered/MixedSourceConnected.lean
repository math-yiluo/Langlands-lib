import Langlands.Endoscopy.CoTempered.MixedSourceStandard
import Langlands.Endoscopy.Classification.AubertCharts
import Langlands.Endoscopy.Classification.LocalAubertOperators

/-! # The source comparison for connected rational charts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts TwistedAubert
open Aubert.General.RationalPointFamily MixedSourceLevis
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a

namespace MixedSourceLevis

/-- Compare each of the three subgroups with its image in the rational chart. -/
def OnChart {L : LocalGroup.{g}} {k : Type g} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] (T : LocalGroup.RationalChart k)
    (c : T.X ≃ₜ* L.X) (P : Ordinary.{g,r} L) (I : Finset T.Roots) : Prop :=
  (∀ y : L.identity.toSubgroup, y ∈ P.P ↔ c.symm y.val ∈ parabolic T.i T.ν I) ∧
  (∀ y : L.identity.toSubgroup, y ∈ P.M ↔ c.symm y.val ∈ levi T.i T.ν I) ∧
  (∀ y : L.identity.toSubgroup, y ∈ P.U ↔ c.symm y.val ∈ unipotent T.i T.ν I)

end MixedSourceLevis

/-- At a connected group use a single rational realization and a bijection
with the subsets of the simple roots, preserving the split ranks of the Levis. -/
def MixedSourceConnectedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (g+1) r,o} K} {D : B.Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    {x : Key K} (A : B.Models) (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    {k : Type g} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (T : LocalGroup.RationalChart k) (c : T.X ≃ₜ* (B.group x).X)
    (hc : ∀ y, y ∈ (B.group x).identity) (j : ↥(standard x.G) ≃ Finset T.Roots),
    A (B.P x).group = T.atGroup.{g,r,g} c hc →
    (∀ q : ↥(standard x.G), splitRank x.G q.val = LocalGroup.ConnectedSystem.exponent T.centerRank (j q)) →
    (∀ q : ↥(standard x.G), OnChart T c (Z.ordinaryChart e q.val) (j q)) →
    A.Induction x 0 Z.ambient ∧ (∀ q ∈ standard x.G, StandardCut (Z.ordinaryChart e q) k) ∧
      ∀ q ∈ standard x.G, ConjugateCuts (Z.ordinaryChart e q) (Z.ordinaryChart e (mate x.G q))

#check MixedSourceConnectedStatement
end Langlands.Endoscopy.CoTempered
