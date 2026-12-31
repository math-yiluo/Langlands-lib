import Langlands.Representation.CuspidalInduction.LiftDirection
import Langlands.Representation.CuspidalInduction.BuildModels

/-! Build the smaller flat from two lifted models, retaining the
given orientation of the incident index. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
universe uk
variable {κ : Type uk} [Field κ]
universe u
variable {G T : Type*} {E : Type u} {V : Type (max u uk)} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    [TopologicalSpace T] [MulAction E T] [AddCommGroup V] [Module κ V]
    {π : Representation κ E V} {q : E →* G}
    {K : T → Subgroup G} {j : SectionAt q K} {P P' : Prop}
    {X I : Type*} {b s : ℝ≥0} {A : CutStep π T X I b} {x : T}
    {H B : T → Subgroup G} [∀ z, CompactSpace (B z)] {L : Subgroup G}
    {F : FlatModel H} {Z : FlatModel B} {R : FlatModel (A.atDepth b)}
    {W : FlatModel (A.atDepth s)}

theorem build_lifted (hp : Extension q) (op : ∀ z, IsOpen (K z : Set G))
    (ob : IsOpen (A.K x s : Set E))
    (stable : ∀ g : G, ∀ z, ∃ t, MovesGroup g (K z) (K t))
    (atS : ∀ z, Lifts j P (B z) (A.K z s))
    (f : FlatLift j P' F R) (w : FlatLift j P Z W) (imp : P → P')
    (i : A.incident x) (u : R.U = A.U i.val) (v : R.Q = A.Q i.val)
    (sub : Z.pts ⊆ F.pts) (point : x ∈ Z.pts)
    (inside : A.region (A.top i.val) ⊆ F.pts) (cover : A.covers F.pts R.U R.Q)
    (cp : CompactSpace L) (le : F.L ≤ L)
    (D : ∀ z ∈ F.pts, AtPoint (B z) L F.U F.Q)
    (inner : AtPoint Z.L L F.U F.Q) (pairs : JoinedPairs K F.U F.Q Z.U Z.Q Z.L)
    (test : ∀ z ∈ Z.pts, CompatibleGroups (F.U ⊓ B z) (F.Q ⊓ B z)
      ((Z.U ⊓ B z) ⊔ (F.U ⊓ Z.L)) ((Z.Q ⊓ B z) ⊔ (F.Q ⊓ Z.L))) :
    ∃ S : A.SmallerFlat s i W.U W.Q, S.before = R ∧ S.afterCut = W := by
  have lx := (D x (sub point)).sub
  have l := (atS x).restrict lx
  let _ := Z.compact
  refine CutStep.build_models (A := A) (s := s) i R W u v
    (by rw [w.locus,f.locus];exact sub) (w.locus.symm ▸ point)
    (by rw [f.locus];exact inside) (by rw [f.locus];exact cover)
    ((atS x).compact_middle l hp ob lx cp) (f.middle.weaken l imp le)
    (fun z hz => (atS z).atPoint l f.pos f.neg (D z (f.locus ▸ hz)) op stable f.pairU f.pairQ)
    (w.middle.atPoint l f.pos f.neg inner op stable f.pairU f.pairQ) ?_
  intro z hz
  exact lift_test f.pos f.neg w.pos w.neg (atS z) w.middle pairs (test z (w.locus ▸ hz))

end CuspidalInduction.Cover
