import Langlands.Endoscopy.Classification.ProperPairTwist
import Langlands.Endoscopy.Classification.ProperFactorLevels

/-! # Ordered descent using connected tests at full degree -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {s : A (B.P x).I} {t : A (B.P y).I} {b : B.C.Block}

open Transfers.Operators

theorem Side.slice_value {U V : Multiset B.C.Block} (H : B.Side x U) (L : B.Side y V)
    {q : B.Presentation H.key} (e : L.key = q.residual)
    (T : SliceChart.{u,v,w,i,g,r,o,a} R q) (ht : T.Connected) (h : H.test) :
    H.value h = L.value (L.fromKey e (T.slice (H.atKey rfl h))) := by
  rw [H.value_atKey rfl,L.value_atKey e,L.atKey_fromKey]
  exact ht _

namespace Transfers.FactorPair
variable (A : D.FactorPair s t b) (T : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation)

/-- At full degree the ordered comparison uses the connected row alone. -/
theorem value_of_connected (ht : T.Connected) (h : (D.E x s).Tests) :
    (D.E x s).value h = (D.E y t).value (A.send T h) := by
  let H := D.choice x s
  let L := D.choice y t
  cases A with
  | pos _ _ e _ k =>
    exact congrArg₂ (· * ·) (Side.slice_value H.pos L.pos e T ht h.1)
      (Side.carry_value.{u,v,w,i,g,r,o} H.neg L.neg k h.2)
  | neg _ _ e _ k =>
    exact congrArg₂ (· * ·) (Side.carry_value.{u,v,w,i,g,r,o} H.pos L.pos k h.1)
      (Side.slice_value H.neg L.neg e T ht h.2)

/-- Only the zero class with a changing factor of full degree needs tests. -/
def TopTests (R : D.Operators) : Prop :=
  (B.P x).family.centralRelations.mkQ s = 0 → A.key.G.degree = x.G.degree →
    ∃ V : R.FactorLevel.{u,v,w,i,g,r,o,a} A.presentation, V.Tests

theorem connected (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z) (top : A.TopTests R) :
    T.Connected := by
  rcases A.degree.lt_or_eq with hl | he
  · exact T.connected_of_realizes ord (lower _ hl A.presentation)
  have hz : (B.P x).family.centralRelations.mkQ s = 0 := by
    by_contra hn
    exact (Nat.ne_of_lt (A.smaller hn)) he
  obtain ⟨V,hV⟩ := top hz he
  exact (T.connected_iff ord V).mpr hV

end Transfers.FactorPair
namespace Transfers.Operators
open OrderedCuts
variable {p : B.Presentation x} {A : D.FactorPair s (project p.keep s) b}

/-- Two ordinary slices and the orbital product formulas for a single
removed pair. All transfer choices are those of the given table. -/
structure PairComparison (R : D.Operators) (p : B.Presentation x) {s : Packet.A (B.P x).I}
    {b : B.C.Block} (A : D.FactorPair s (project p.keep s) b) where
  ambient : SliceChart.{u,v,w,i,g,r,o,a} R p
  factor : SliceChart.{u,v,w,i,g,r,o,a} R A.presentation
  single : ambient.Single b
  matrix : GeneralLinear.BlockChart.{u,v,w,i,g,r,o,l} R.linear b
  twists : R.linear.BlockTwists b matrix
  measure : single.Normalized
  factorMeasure : (A.single factor).Normalized
  upper : D.OrderedCuts x s
  lower : D.OrderedCuts p.residual (project p.keep s)
  orbits : PairOrbits ambient A factor upper lower (A.weight factor single matrix)
  descent : upper.Descent
  upperMatches : upper.Realizes
  lowerMatches : lower.Realizes

namespace PairComparison
variable (M : PairComparison.{u,v,w,i,g,r,o,a,l} R p A)

/-- The contracted tests match for the prescribed ordered choices. -/
theorem matching (hs : p.Together s A.side) {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) {h : (D.E x s).Tests} (hm : (D.E x s).Matches f h) :
    (D.E p.residual (project p.keep s)).Matches (M.ambient.descend f) (A.send M.factor h) :=
  M.orbits.matching M.descent M.upperMatches M.lowerMatches
    (A.theta_weight M.factor M.single M.matrix M.measure M.factorMeasure M.twists) hs hf hm

include M in
theorem ordered (hs : p.Together s A.side)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (lower : ∀ z : Key K, z.G.Smaller x.G → R.Compatible z) (top : A.TopTests R) :
    OrderedReduction.{u,v,w,i,g,r,o,a} R x s := by
  let C := M.ambient
  refine ⟨p,C.hp,project p.keep s,C.nonarch,C.countable,C.gl,C.residual,C.chart,hs.lift,?_⟩
  intro f hf h hm
  exact orderedSpan.single (C.supported hs hf) (M.matching hs hf hm)
    (A.value_of_connected M.factor (A.connected M.factor ord lower top) h)

end PairComparison
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
