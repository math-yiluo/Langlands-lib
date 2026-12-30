import Langlands.Endoscopy.CoTempered.OrderedBounded

/-! # Ordered charts on the bounded table via the identity parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates PacketTable.Transfers MeasureTheory
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open LocalGroup.OrderedOrbits Aubert.General.RationalPointFamily OrderedSwap

universe t v k i g r o a l f b d s z

namespace OrderedBounded
variable {V : Type t} [Group V] [TopologicalSpace V]
    {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
    {L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V} {G : Index (Quadratic V)}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree}
    {A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S}
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : (L.table G.extension).Operators.{t,v,k,i,g,r,o,g} F}
    {I : Reflections.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension)}
    {ho : RationalAubertOppositeInductionStatement.{g,r}}
    (H : Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T I ho)

set_option maxHeartbeats 3600000 in
include H in
/-- The identity parabolic supplies both Haar regularity and the old row's
terminal terms even when the group has degree `G.degree` but differs from `G`. -/
private theorem terminal (ha : U.Assigned) (x : Key G.extension)
    (hx : x.G.degree ≤ G.degree) (c : x.G.CoTempered x.ψ)
    (out : Outer.{t,v,k,i,g,max (g+1) r,o} (L.table G.extension) x) :
    ((L.table G.extension).group x).haar.Regular ∧
    OrderedTerminal.Terms.{t,v,k,i,g,max (g+1) r,o,g} (U.source x hx c).swap
      (I x out) (T.models ((L.table G.extension).P x).group) := by
  let B := L.table G.extension
  let X := U.source x hx c
  let p := PacketTable.Presentation.whole B x
  let q := PacketTable.Presentation.whole B X.swap.original
  have need : Needed.{t,v,k,i,g,r,o} G p := Or.inr ⟨out, rfl⟩
  constructor
  · obtain ⟨J⟩ := H.operators x hx c p need
    let : SecondCountableTopology (B.group x).X := J.Q.countRes
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  -- The residual row is X itself, and the block comparison is indexed by Fin 0.
  obtain ⟨e, he⟩ : ∃ e, AssignedBy X U.J e := ha x hx c
  have cmp := (H.pairs x hx c p need c q rfl rfl (fun j => Fin.elim0 j)).1 e he
  rcases cmp with ⟨_, ι, lc, na, ft, lo, C, Z, μ, haar, terms, _⟩ | conn
  · exact ⟨lc, na, ι, ft, lo, C, Z, μ, haar, terms⟩
  · obtain ⟨_, _, mem_identity, _⟩ := conn
    exact ((I x out).not_mem (mem_identity _)).elim

set_option maxHeartbeats 3400000 in
/-- Use the same ordered cuts for descent and the original rows. The operator
and pair fields of the analysis only require presentations in range. -/
private theorem analysisData [CharZero F] (D : Lemmas.{t,v,k,i,g,r,o,a,l,f,b,d,s,z})
    (ha : U.Assigned) (H : Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T I D.localData.opposite) :
    OrderedAnalysis.Data.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} L G U A T.models I D.localData.opposite := by
  refine ⟨H.duality, ?_, terminal H ha, ?_, ?_⟩
  · intro x hx c s
    obtain ⟨Y, geo, common⟩ := H.cuts x hx c s
    exact ⟨Y, D.cuts.2 D.criteria D.signs D.connected D.localData.orbital D.localData.matching
      D.matching D.chart T Y (U.source x hx c).swap (L.presents _) H.catalog geo common⟩
  · exact fun x hx p => H.operators x hx.bound hx.2 p (Or.inl hx)
  · exact fun x hx p => H.pairs x hx.bound hx.2 p (Or.inl hx)

end OrderedBounded

set_option maxHeartbeats 5200000 in
/-- Transport the inputs to the degree cap and apply the ordered comparison
with the packet models over the fixed ground field. -/
theorem orderedBounded : OrderedBoundedStatement.{t,v,k,i,g,r,o,a,l,f,b,d,s,z} := by
  intro D V _ _ L G hp ht pair endpoint even Λ S A U rows tw choices R F U' H T I data
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
  have ha : U'.Assigned := (D.family U).1.mpr rows.assigned
  obtain ⟨packet, temp⟩ := D.cut L G G.degree le_rfl
  refine D.comparison D.cut D.exchange D.fibers D.localData.lifts D.localData.orbital
    D.localData.transfer D.localData.matching L G hp ht pair even A U rows tw choices T.models I ?_
  refine D.analysis D.localData R G (packet hp) (temp ht) endpoint ?_ F U' ha T.models I
    (OrderedBounded.analysisData D ha data)
  intro x hx h
  exact (D.fibers.2 L G ht pair G.extension x hx h (even x hx h)).1

end Langlands.Endoscopy.CoTempered
