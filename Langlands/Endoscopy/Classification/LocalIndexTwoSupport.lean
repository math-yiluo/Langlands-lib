import Langlands.Endoscopy.Classification.LocalIndexTwoNormalization
import Langlands.Endoscopy.Classification.LocalComponentSupport

/-! # Rational supports of the index-two packet operator -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet MeasureTheory GroupScheme LocalGroup
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

attribute [local instance] LocalGroup.identity_locallyCompactSpace
  LocalGroup.identityHaar_isHaarMeasure

namespace LocalGroup.RationalChart
variable (D : RationalChart k) {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.identity)

/-- Transport the restriction of the packet Haar measure to the connected chart. -/
def componentMeasure : Measure D.X := L.identityHaar.map e.symm

instance componentMeasure_haar : (D.componentMeasure e).IsHaarMeasure :=
  e.symm.isHaarMeasure_map L.identityHaar

end LocalGroup.RationalChart

namespace LocalGroup.ExtensionSystem
variable {L : LocalGroup.{g}} {R : Type} [Fintype R] [LinearOrder R]
    [NonarchimedeanGroup L.identity.toSubgroup] {S : ExtensionData L R}
    (I : ExtensionSystem.{g,max (a+1) r} L R S)

/-- The supporting cuspidal series for the constituent in the index-two
complex, written on the rational points of the identity component. -/
structure RationalSupport (k : Type a) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where
  chart : RationalChart k
  e : chart.X ≃ₜ* L.identity
  roots : R ≃ chart.Roots
  center : S.z = chart.centerRank
  series : ∀ π, chart.ComponentSeries.{g,max g r,a} e (chart.componentMeasure e) (I.W π)
    ((I.support π).map roots.toEmbedding)

namespace RationalSupport
variable {I} (A : I.RationalSupport k) (π : L.Irr.{g,max g (a+1) r})

abbrev label := A.chart.componentLabel.{g,max g r,a} A.e (A.chart.componentMeasure A.e)
  (I.W π) (I.irreducible π)

theorem rank_eq :
    I.models.rank π = rationalCharacterRank
      (A.chart.standardLevi ((I.support π).map A.roots.toEmbedding)) := by
  rw [RationalChart.standardLevi, ← A.chart.exponent_eq]
  change I.rank π = _
  rw [I.rank_eq_exponent, A.center]
  unfold ConnectedSystem.exponent
  rw [Fintype.card_congr A.roots, Finset.card_map]

end RationalSupport
end LocalGroup.ExtensionSystem

namespace PacketTable.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g (a+1) r,o} K}
    (T : B.Operators.{u,v,w,i,g,max g r,o,a} k)
    {G : B.C.G} (h : B.C.kind G = .evenO)
    {R : Type} [Fintype R] [LinearOrder R]
    [NonarchimedeanGroup (B.Y.group G).identity.toSubgroup]
    {S : ExtensionData (B.Y.group G) R}
    (I : ExtensionSystem.{g,max (a+1) r} (B.Y.group G) R S)
    (A : I.RationalSupport k) (π : B.S.Irr G)

theorem indexTwo_supports (hm : T.full G h = I.models) :
    T.Supports G π (A.chart.standardLevi
      ((A.chart.system.{a,max g r} (A.chart.componentMeasure A.e)).support (A.label π))) := by
  refine T.supports_of_component h π A.chart A.e (A.chart.componentMeasure A.e)
    (I.W π) (I.irreducible π) (I.j π) (I.j_ne π) A.roots (I.support π) (A.series π) ?_
  rw [hm]
  exact (I.rank_eq_exponent π).trans (congrArg (fun z => ConnectedSystem.exponent z
    (I.support π)) A.center)

theorem indexTwo_computes (hm : T.full G h = I.models) : (T.models G).Computes π := by
  rw [models, dite_eq_left h, hm]
  exact I.computes π

theorem indexTwo_rank (hm : T.full G h = I.models) :
    T.rank G π = rationalCharacterRank
      (A.chart.standardLevi ((I.support π).map A.roots.toEmbedding)) := by
  rw [rank, models, dite_eq_left h, hm]
  exact A.rank_eq π

end PacketTable.Operators
end Langlands.Endoscopy.Classification
