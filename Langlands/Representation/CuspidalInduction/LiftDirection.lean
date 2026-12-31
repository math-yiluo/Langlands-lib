import Langlands.Representation.CuspidalInduction.LiftJoins
import Langlands.Representation.CuspidalInduction.BuildDirection

/-! Compact middle factors and directions upstairs. All four factor
tests use actual subgroup lifts, also when the middle contains the kernel. -/

noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable {K : T → Subgroup G} {j : SectionAt q K} {P : Prop}

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]
    {L M : Subgroup G} {H I : Subgroup E}

omit [IsTopologicalGroup G] [T2Space E] in
theorem Lifts.compact_middle (b : Lifts j P L H) (l : Lifts j P M I)
    (hp : Extension q) (op : IsOpen (H : Set E)) (inc : M ≤ L)
    (cp : CompactSpace M) : CompactSpace I := by
  rw [l.eq (b.restrict inc) rfl]
  apply isCompact_iff_compactSpace.mp
  exact ((proper hp).isCompact_preimage (isCompact_iff_compactSpace.mpr cp)).inter_right
    (H.isClosed_of_isOpen op)

omit [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E] in
theorem Lifts.weaken {P' : Prop} (a : Lifts j P L H) (b : Lifts j P' M I)
    (imp : P' → P) (incl : L ≤ M) : H ≤ I :=
  fun e he => (b.mem e).mpr ⟨incl (a.proj he),fun h => ((a.mem e).mp he).2 (imp h)⟩

variable {A : T → Subgroup G} {B : T → Subgroup E} [∀ x, CompactSpace (A x)]
    {F : FlatModel A} {R : FlatModel B} {U Q : Subgroup G} {W V : Subgroup E}
    {x y : T}

theorem lift_direction (hp : Extension q)
    (op : ∀ z, IsOpen (K z : Set G)) (ob : IsOpen (B x : Set E))
    (stable : ∀ g : G, ∀ z, ∃ t, MovesGroup g (K z) (K t))
    (bx : Lifts j P (A x) (B x)) (by' : Lifts j P (A y) (B y))
    (f : FlatLift j P F R) (hx : x ∈ R.pts) (hy : y ∈ R.pts)
    (u : Lifts j True U W) (v : Lifts j True Q V) (pu : SectionAt.Paired K U)
    (pv : SectionAt.Paired K Q) (pairs : JoinedPairs K F.U F.Q U Q M)
    (cp : CompactSpace M) (inner : AtPoint M F.L F.U F.Q)
    (a : AtPoint (A x) M U Q) (b : AtPoint (A y) M U Q)
    (left : CompatibleGroups (F.U ⊓ A x) (F.Q ⊓ A x)
      ((U ⊓ A x) ⊔ (F.U ⊓ M)) ((Q ⊓ A x) ⊔ (F.Q ⊓ M)))
    (right : CompatibleGroups (F.U ⊓ A y) (F.Q ⊓ A y)
      ((U ⊓ A y) ⊔ (F.U ⊓ M)) ((Q ⊓ A y) ⊔ (F.Q ⊓ M)))
    (grow : U ⊓ A x ≤ U ⊓ A y) (shrink : Q ⊓ A y ≤ Q ⊓ A x) :
    Nonempty (R.Direction hx hy W V) := by
  have m := bx.restrict a.sub
  let _ := cp
  refine ⟨assemble_direction R hx hy _ W V (bx.compact_middle m hp ob a.sub cp)
    (m.atPoint f.middle f.pos f.neg inner op stable f.pairU f.pairQ)
    (bx.atPoint m u v a op stable pu pv) (by'.atPoint m u v b op stable pu pv)
    (lift_test f.pos f.neg u v bx m pairs left)
    (lift_test f.pos f.neg u v by' m pairs right)
    ((u.inter bx).mono (u.inter by') grow) ((v.inter by').mono (v.inter bx) shrink)⟩

end CuspidalInduction.Cover
