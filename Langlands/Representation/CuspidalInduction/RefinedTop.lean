import Langlands.Representation.CuspidalInduction.SupportRank

/-! On saturated support the old and refined top dimensions agree.
At each point in the closure of a top cell, choose a full-dimensional
refined cell with this same point in its closure. -/
noncomputable section
namespace CuspidalInduction.Strata.Refined
open Filter Topology
variable {T : Type*} [TopologicalSpace T] {A B : Strata T} {S : Set T}
    (sub : A.Refined B) (sat : A.Saturated S)
include sub sat

theorem dimension (live : S.Nonempty) : B.dim S = A.dim S := by
  obtain ⟨x,hx,e⟩ := A.high S live
  exact A.dim_same B sub (Set.Subset.rfl) (A.belongs S hx e) isOpen_univ
    ⟨x,Set.mem_univ _,A.inside x⟩ (fun _ hy => sat x hx hy.2)

theorem carrier_top {c : Set T} (hc : c ∈ B.top S) {y : T} (hy : y ∈ c) :
    A.cell y ∈ A.top S ∧ c ⊆ A.cell y ∧ B.grade y = A.grade y := by
  obtain ⟨x,hx,e,rfl⟩ := hc
  have he := (B.rank hy).trans (e.trans (sub.dimension sat ⟨x,hx⟩))
  have sy := sat x hx (sub.carrier x hy)
  have g := le_antisymm (sub.le y) ((A.le S sy).trans he.ge)
  exact ⟨A.belongs S sy (g.symm.trans he),by rw [← B.same hy]; exact sub.carrier y,g⟩

theorem incident_top {c : Set T} (hc : c ∈ A.top S) {x : T} (hx : x ∈ closure c) :
    ∃ y ∈ c, x ∈ closure (B.cell y) ∧ B.cell y ∈ B.top S ∧ B.grade y = A.grade y := by
  obtain ⟨t,ht,e,rfl⟩ := hc
  obtain ⟨O,subO,op,mem⟩ := mem_nhds_iff.mp (B.near x)
  obtain ⟨p,hp,pc⟩ := (mem_closure_iff.mp hx) O op mem
  obtain ⟨y,hy,yp,rank⟩ := sub.dense p O op hp
  have yc := (A.same pc) ▸ yp
  have equal := rank.trans (A.rank pc)
  have top := (equal.trans e).trans (sub.dimension sat ⟨t,ht⟩).symm
  exact ⟨y,yc,subO hy,B.belongs S (sat t ht yc) top,rank.trans (A.rank yp).symm⟩

end CuspidalInduction.Strata.Refined
