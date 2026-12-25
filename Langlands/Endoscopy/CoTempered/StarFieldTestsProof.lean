import Langlands.Endoscopy.CoTempered.StarFieldTests

/-! # Scalar tests at the selected summands -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates MainDiagram
open scoped Classical
universe u g r i o w t v k a l e h z j d m n

namespace GoodPart
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y : Key K}

private theorem single {n : ℕ} (f : Fin n → ℕ) (h : n = 1) (j : Fin n) :
    (List.ofFn f).sum = f j := by
  subst n
  fin_cases j
  simp

/-- Replacing the inducing parameter of a one-block presentation by its good
part strictly lowers the ambient degree when the bad part is nonempty. -/
theorem degree_lt_of_bad {p : B.Presentation x} {q : B.Presentation y} (h : GoodPart p q)
    (bad : (B.P p.residual).bad ≠ 0) : y.G.degree < x.G.degree := by
  have lt : q.residual.G.degree < p.residual.G.degree := by
    rw [← B.degree, ← B.degree, h.part]
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero bad
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hc
    have pos : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, ECR.Catalog.dimension, hs,
      Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons]
    omega
  let j : Fin p.t := ⟨0, h.one.symm ▸ Nat.zero_lt_one⟩
  let k : Fin q.t := ⟨0, h.one'.symm ▸ Nat.zero_lt_one⟩
  rw [p.balance, q.balance, single _ h.one j, single _ h.one' k, h.block j k]
  exact Nat.add_lt_add_right lt _
end GoodPart

set_option maxHeartbeats 4000000 in
/-- The equation of Corollary 6.5.2 at a selection over each inducing
occurrence, read in the marked diagram, gives the scalar tests; with a
multiplicity-free ambient packet it gives the distinguished action. -/
theorem starFieldTests : StarFieldTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,e,h,z,j,d,m,n} := by
  intro lem V _ _ L G hp Λ S A coords range W _ names steps x hx p one N real H norm free
  obtain ⟨basis⟩ := names
  obtain ⟨j₀,hr⟩ := H.standard
  obtain ⟨weil,source⟩ := lem.presentation lem.field lem.source lem.reducible lem.tensor L G A coords range
  have cat := (lem.catalog coords A.M.models (lem.field lem.reducible lem.tensor A.M).1).1
  have packet : L.PacketInput x.G := by
    rcases hx.1 with eq | lt
    · rw [eq]
      exact hp
    · exact ⟨fun ψ _ => hp.2 x.G lt ψ, fun J h => hp.2 J (h.trans lt)⟩
  let dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S := A.domain (L.ops G.extension)
  have tests : HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops G.extension) p N := by
    intro d
    obtain ⟨I,Q,ex,selected⟩ := source x hx p one j₀ N hr H.deletion d
    have pure {y : Key G.extension} {q : (L.table G.extension).Presentation y}
        {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table G.extension) q}
        {M : q.Counts} {z : M.Occ} (H : StarMarked (L.ops G.extension) S T M z)
        (hs : starScope L G dom H) (good : ((L.table G.extension).P q.residual).bad = 0) :
        H.PureCoordinates W (starScope L G dom) := by
      obtain ⟨C,hC,⟨e⟩⟩ := weil H hs good
      exact ⟨hs,C,hC,⟨basis.trans e⟩⟩
    have remove (Y : StarSelection (L.ops G.extension) N Q)
        (bad : ((L.table G.extension).P p.residual).bad ≠ 0) :
        Nonempty (StarRemoval.{u,g,max g r,i,o,w,t,v,k,a,l,e,h} Y.mark W (starScope L G dom)) := by
      obtain ⟨D⟩ := (selected Y).2.2 bad
      refine ⟨⟨D.P,range,fun {n} => (lem.reducible Y.X.factors.F Y.X.factors.E n).1,
        D.induced,D.endpoint,?_⟩⟩
      intro Z
      have lt := (Z.part.degree_lt_of_bad bad).trans_le hx.bound
      exact pure Z.Y ⟨⟨Or.inr lt,Z.ambientCo⟩,D.domain Z⟩ Z.pure
    obtain ⟨Y,eqn⟩ := lem.reduction lem.select lem.existence lem.removal lem.gamma
      lem.induction.1 lem.induction.2 lem.chain lem.scalar lem.good lem.values lem.mixed lem.one
      lem.summand (L.ops G.extension) S W (starScope L G dom) cat steps N real d I Q ex
      (fun Y => pure Y.mark ⟨hx,(selected Y).1⟩) remove
    obtain ⟨col,act⟩ := PacketSeries.selectedTest Y
      (H.marked Y (selected Y).1 (selected Y).2.1) packet norm free
    exact ⟨Y.s,Y.X,Y.key,col.maps,Y.diagram col.maps rfl,act eqn⟩
  exact ⟨tests,fun mf D => ((lem.summand (L.ops G.extension) p).2 N D mf).2 tests⟩

end Langlands.Endoscopy.CoTempered
