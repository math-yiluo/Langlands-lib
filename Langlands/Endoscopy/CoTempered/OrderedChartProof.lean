import Langlands.Endoscopy.CoTempered.OrderedChart

/-! # Matching the connected product through rational test functions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open SimultaneousTransfer LocalGroup.OrderedOrbits
open scoped Classical
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a b z

namespace OrderedResidual
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} {Y : D.OrderedCuts x s}

private theorem transport_pair (B : PacketTable.{u,v,w,i,g,r,o} K) {G H G' H' : B.C.G}
    (e : G = G') (d : H = H') (f : B.S.ConnectedTest G) (k : B.S.ConnectedTest H) :
    transport B e d (SchwartzBruhat.tensor f.val k.val) =
      SchwartzBruhat.tensor (show B.S.ConnectedTest G' from e ▸ f).val
        (show B.S.ConnectedTest H' from d ▸ k).val := by
  subst G' H'
  rfl

/-- The comparison on connected products specializes to tensors of
connected tests at the ordered keys. -/
theorem Geometry.realizesPair (H : Geometry Y) : Y.Realizes := by
  intro f hf t
  have hc : Connected D x s (SchwartzBruhat.tensor t.1.val t.2.val) := by
    rintro ⟨p,q⟩ hn
    change t.1.val.val p * t.2.val.val q ≠ 0 at hn
    exact ⟨by_contra fun hp => hn (mul_eq_zero_of_left (t.1.property p hp) _),
      by_contra fun hq => hn (mul_eq_zero_of_right _ (t.2.property q hq))⟩
  have eq : toKeys D x s (SchwartzBruhat.tensor t.1.val t.2.val) = OrderedCuts.pair t :=
    transport_pair B (congrArg ECR.Parameter.group (D.choice x s).pos.eq.symm)
      (congrArg ECR.Parameter.group (D.choice x s).neg.eq.symm) t.1 t.2
  rw [← eq]
  exact H.realizes f hf _ hc

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {V : StableSpace F}
    {m : LocalMatching X V}

private theorem auxiliary (hm : Transfer.MatchingStatement.{b})
    (h : Nonempty (LocalMatching.LocalSolutions.{b,z} m)) (f : X.tests.Test) :
    ∃ v : V.tests.Test, Transfer.Matches m.A f v := by
  obtain ⟨sol⟩ := h
  have laws := (hm X.G V.H V.J X.α V.θ V.φ m.N X.D V.E V.S m.A m.measures).2.2
    X.d V.s (fun δ => NormData.consistent (m.reps δ))
  exact laws.2.2.mpr sol.existsMatches f

set_option maxHeartbeats 1400000 in
/-- A product chart with local solutions gives the residual geometry on the
connected product. -/
theorem ProductChart.geometry (C : ProductChart Y m) (ho : OrderedOrbitalStatement.{g,b})
    (hm : Transfer.MatchingStatement.{b}) (h : Nonempty (LocalMatching.LocalSolutions.{b,z} m))
    (grid : Y.GridSpan) : Geometry Y := by
  have eq : ∀ f, B.S.Support (B.P x) s f → ∀ k, Connected D x s k →
      ((D.E x s).transfer.matching _ _ _ (D.E x s).xi f k ↔
        Y.groupOrbits.Matches f (toKeys D x s k)) := by
    intro f hf k hk
    obtain ⟨v,hv,e⟩ := C.embedding k hk
    exact (e f hf).trans ((ho C.classes (C.onSource f hf) hv).2.2 hm).symm
  refine ⟨?_,eq,?_,grid⟩
  · intro he δ
    obtain ⟨d,rfl⟩ := C.classes.covers δ
    exact C.points he d
  · intro f hf
    obtain ⟨v,hv⟩ := auxiliary hm h (C.source f)
    obtain ⟨k,hk,ht⟩ := C.cover v
    exact ⟨k,hk,(eq f hf k hk).mpr ((ho C.classes (C.onSource f hf) ht).2.1 hv)⟩

set_option maxHeartbeats 1400000 in
private theorem levi (ho : OrderedOrbitalStatement.{g,b}) (hm : Transfer.MatchingStatement.{b})
    (h : Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F) : Y.LeviMatches := by
  intro p z f hf
  obtain ⟨X,V,m,C,src,tgt,sol⟩ := h p z
  obtain ⟨u,hu⟩ := src f hf
  obtain ⟨v,hv⟩ := auxiliary hm sol u
  obtain ⟨k,hk⟩ := tgt v
  exact ⟨k,(ho C hu hk).2.1 hv⟩

end OrderedResidual

set_option maxHeartbeats 1600000 in
theorem orderedChart : OrderedChartStatement.{u,v,w,i,g,r,o,a,b,z} := by
  intro ho hm F _ _ _ _ _ W _ _ K B D x s Y X V m C sol grid
  have H := C.geometry ho hm sol grid
  refine ⟨H,H.realizesPair,?_⟩
  intro charts rad meas lifts
  exact ⟨H.realizesPair,rad,meas,OrderedResidual.levi ho hm charts,grid,lifts⟩

end Langlands.Endoscopy.CoTempered
