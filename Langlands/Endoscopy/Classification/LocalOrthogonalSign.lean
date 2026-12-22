import Langlands.Endoscopy.Classification.LocalOrthogonalAubert
import Langlands.Endoscopy.Classification.LocalAubertTerminal
import Langlands.Endoscopy.Classification.LocalAubertSignProof
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.Classification.SwapLabels

/-! # The support sign and the virtual comparison on one system of operators -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.JordanOrder LocalGroup GroupScheme Aubert.General CoTempered
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a l t b m

variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

attribute [local instance] LocalGroup.identity_locallyCompactSpace
  LocalGroup.identityHaar_isHaarMeasure

namespace LocalGroup.ExtensionSystem.RationalSupport
variable {L : LocalGroup.{g}} {R : Type} [Fintype R] [LinearOrder R]
    [NonarchimedeanGroup L.identity.toSubgroup] {S : ExtensionData L R}
    {I : ExtensionSystem.{g,max (a+1) r} L R S}
    (A : I.RationalSupport k) (π : L.Irr.{g,max g (a+1) r})

/-- Cuspidality of the actual constituent on the rational points. -/
def Cuspidal : Prop :=
  let C := A.chart.system.{a,max g r} (A.chart.componentMeasure A.e)
  IsCuspidal C.P C.M C.U C.h C.closed (SmoothRep.pullback A.e (I.W π))

theorem rank_cuspidal (hc : A.Cuspidal π) :
    I.models.rank π = rationalCharacterRank A.chart.G := by
  have hs : (I.support π).map A.roots.toEmbedding = Finset.univ :=
    A.chart.cuspidal_index.{max g r,a} hc (A.series π)
  rw [A.rank_eq, hs, RationalChart.standardLevi, ← A.chart.exponent_eq,
    ← A.chart.centerRank_eq]
  simp [ConnectedSystem.exponent]

end LocalGroup.ExtensionSystem.RationalSupport

namespace LocalGroup.ExtensionChart
variable {L : LocalGroup.{g}} (E : ExtensionChart.{g,max (a+1) r} L)
    (π : L.Irr.{g,max g (a+1) r})

def CuspidalEnd (k : Type a) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : Prop := by
  let := E.finite
  let := E.order
  let := E.nonarch
  exact ∃ A : E.system.RationalSupport k,
    A.Cuspidal π ∧ rationalCharacterRank A.chart.G = 0

theorem rank_zero (hc : E.CuspidalEnd π k) : E.models.rank π = 0 := by
  let := E.finite
  let := E.order
  let := E.nonarch
  obtain ⟨A, hA, hG⟩ := hc
  exact (A.rank_cuspidal π hA).trans hG

end LocalGroup.ExtensionChart

namespace PacketTable.GeometricOperators
open AubertFamily
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g (a+1) r,o} K}
    (T : B.GeometricOperators.{u,v,w,i,g,r,o,a} k)

/-- A cuspidal representation with zero rational character rank on the
connected group, or the analogous constituent in positive orthogonal degree. -/
def CuspidalEnd (G : B.C.G) (π : B.S.Irr G) : Prop :=
  if h : B.C.kind G = .evenO then
    ∀ hp : 0 < (B.index G).degree, (T.extension G h hp).CuspidalEnd π k
  else (T.chart G h).PointCuspidal.{g,max g r,a} (T.equiv G h) π ∧
    rationalCharacterRank (T.chart G h).G = 0

theorem rank_zero (G : B.C.G) (π : B.S.Irr G) (hc : T.CuspidalEnd G π) :
    T.operators.rank G π = 0 := by
  unfold CuspidalEnd at hc
  split at hc
  next h =>
    unfold Operators.rank Operators.models
    rw [dite_eq_left h]
    by_cases hp : 0 < (B.index G).degree
    · rw [T.positive G h hp]
      exact (T.extension G h hp).rank_zero π (hc hp)
    · simp [operators, hp, zeroAubert]
  next h => exact (T.operators.rank_cuspidal h π hc.1).trans hc.2

variable {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,max g (a+1) r,o,l} n}
    {P : StarPlace.{t,u} W}

/-- The nonterminal formulas use the ranks of these very operators. At a
reduced discrete entry the hypothesis concerns the rational representation. -/
structure SignInput (A : U.Bases) (M : StarFieldModels P B) where
  duality : U.J = B.duality T.operators.models
  labels : WeilLabels A M
  catalog : BlockTraceCatalog B
  branches : Branches.{u,v,w,i,g,max g (a+1) r,o,l,b,m} A T.operators.rank
  terminal : ∀ e : U.Entry, e.Discrete A → Reduced e.length (e.base A) e.value →
    T.CuspidalEnd _ (e.row.swap.old.label e.index)

namespace SignInput
variable {T} {A : U.Bases} {M : StarFieldModels P B}
    (H : T.SignInput.{u,v,w,i,g,r,o,a,l,t,b,m} A M)

def derivatives : Derivatives A :=
  H.labels.derivatives H.catalog H.branches (localIndependence.2 B)
    (T.operators.entry_sign H.duality)
    (fun e hd hr => T.rank_zero _ _ (H.terminal e hd hr))

include H in
theorem star_virtual : U.Star ∧ U.Virtual :=
  ⟨(localAubertSign U A).2 H.derivatives.reductions, T.virtual U H.duality⟩

end SignInput
end PacketTable.GeometricOperators
end Langlands.Endoscopy.Classification
