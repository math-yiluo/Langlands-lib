import Langlands.Representation.CuspidalInduction.LiftFlat

/-! The two lifted flats can be compared at a common germ. Choose
the lift of the transporter as the product of its radical lifts. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable {K A : T → Subgroup G} {B : T → Subgroup E} {j : SectionAt q K} {P : Prop}
    {F F' : FlatModel A} {R R' : FlatModel B}

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E] [∀ x, CompactSpace (A x)]
    [MulAction G T] (op : ∀ x, IsOpen (K x : Set G))
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    (atLevel : ∀ x, Lifts j P (A x) (B x))

include op stable atLevel in
theorem lift_reach (a : FlatLift j P F R) (b : FlatLift j P F' R') {x : T}
    (reach : F.Reach F' x) :
    letI := MulAction.compHom T q
    Nonempty (R.Reach R' x) := by
  let _ := MulAction.compHom T q
  obtain ⟨e,he,ge⟩ := lift_germ (atLevel x) a.middle a.pos a.neg stable reach.group
  have pu := paired_move a.pairU stable reach.pos
  have pv := paired_move a.pairQ stable reach.neg
  have u := Lifts.radical j pu
  have v := Lifts.radical j pv
  refine ⟨⟨e,_,_,fun z hz => Lifts.atPoint (atLevel z) b.middle u v
    (reach.aligned z (b.locus ▸ hz)) op stable pu pv,?_,ge,?_,
    a.middle.move b.middle stable (by rw [he];exact reach.levi),
    a.pos.move u stable (by rw [he];exact reach.pos),
    a.neg.move v stable (by rw [he];exact reach.neg)⟩⟩
  · intro z hz
    have hz' : z ∈ F'.pts := b.locus ▸ hz
    apply AtPoint.compat_from_groups
    exact (b.pos.inter (atLevel z)).compatible (b.neg.inter (atLevel z))
      (u.inter (atLevel z)) (v.inter (atLevel z))
      (base_compatible _ _ (reach.compatible z hz'))
  intro z hz
  change q e • z ∈ R'.pts
  rw [he,b.locus]
  exact reach.maps _ (a.locus ▸ hz)

end CuspidalInduction.Cover
