import Langlands.Representation.CuspidalInduction.LiftCompatible

/-! Lift an offered flat without changing its locus. The compact middle
subgroup may be computed at any point of that locus. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable {K A : T → Subgroup G} {B : T → Subgroup E} {j : SectionAt q K} {P : Prop}
    {F F' : FlatModel A} {R R' : FlatModel B}

structure FlatLift (j : SectionAt q K) (P : Prop) (F : FlatModel A) (R : FlatModel B) : Prop where
  locus : R.pts = F.pts
  middle : Lifts j P F.L R.L
  pos : Lifts j True F.U R.U
  neg : Lifts j True F.Q R.Q
  pairU : SectionAt.Paired K F.U
  pairQ : SectionAt.Paired K F.Q

omit [TopologicalSpace G] in
theorem paired_move {U W : Subgroup G} {g : G} (h : SectionAt.Paired K U)
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    (m : MovesGroup g U W) : SectionAt.Paired K W := by
  intro a ha b hb
  obtain ⟨x,hx,hy⟩ := h _ ((m.inv a).mp ha) _ ((m.inv b).mp hb)
  obtain ⟨y,move⟩ := stable g x
  exact ⟨y,(move.inv a).mpr hx,(move.inv b).mpr hy⟩

theorem lift_germ {C L U Q : Subgroup G} {H M W S : Subgroup E}
    (d : Lifts j P C H) (l : Lifts j P L M) (u : Lifts j True U W) (v : Lifts j True Q S)
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    {g : G} (a : GermProduct C L U Q g) :
    ∃ e : E, q e = g ∧ GermProduct H M W S e := by
  obtain ⟨p,hp,t,ht,m,n,eq⟩ := a.split
  obtain ⟨f,hf,ef⟩ := u.get hp
  obtain ⟨z,hz,ez⟩ := v.get ht
  refine ⟨f*z,by rw [map_mul,ef,ez,eq],
    ⟨f,hf,z,hz,d.move d stable (by rwa [ef]),d.move d stable (by rwa [ez]),rfl⟩,?_,?_⟩
  · exact fun _ he => u.move u stable (a.positive _ (l.proj he))
  exact fun _ he => v.move v stable (a.negative _ (l.proj he))

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E] [∀ x, CompactSpace (A x)]
    (op : ∀ x, IsOpen (K x : Set G))
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    (atLevel : ∀ x, Lifts j P (A x) (B x))

include atLevel op stable in
theorem lift_flat (hp : Extension q) (ob : ∀ x, IsOpen (B x : Set E))
    {x : T} (hx : x ∈ F.pts) (pu : SectionAt.Paired K F.U) (pv : SectionAt.Paired K F.Q) :
    ∃ R : FlatModel B, FlatLift j P F R := by
  let M := F.L.comap q ⊓ B x
  have l : Lifts j P F.L M := (atLevel x).restrict (F.atPt x hx).sub
  have cm : CompactSpace M := by
    let _ := F.compact
    apply isCompact_iff_compactSpace.mp
    exact ((proper hp).isCompact_preimage (isCompact_iff_compactSpace.mpr F.compact)).inter_right
      ((B x).isClosed_of_isOpen (ob x))
  have u := Lifts.radical j pu
  have v := Lifts.radical j pv
  let R : FlatModel B := {
    pts := F.pts
    L := M
    U := j.above pu
    Q := j.above pv
    compact := cm
    atPt := fun z hz => Lifts.atPoint (atLevel z) l u v (F.atPt z hz) op stable pu pv }
  exact ⟨R,rfl,l,u,v,pu,pv⟩

end CuspidalInduction.Cover
