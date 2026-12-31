import Langlands.Representation.CuspidalInduction.WholeFaces
/-! First open cells of real segments. An arbitrary point chosen in the
initial cell changes if we shorten the segment. Only the carrier, hence
the projection on that carrier, needs to be unchanged. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w a d
variable {T : Type v} [TopologicalSpace T] {A : Strata T}
    {seg : T → T → Set T} {first : T → T → T}

def sameGerm (A : Strata T) (first : T → T → T) (y z a b : T) : Prop :=
  A.cell (first a y) = A.cell (first a z) ∧ A.face b (first a y)

structure FirstGerms (A : Strata T) (seg : T → T → Set T) (first : T → T → T) : Prop where
  near : ∀ a z, first a z ∈ seg a z
  coface : ∀ a z, A.face a (first a z)
  finite : ∀ a z, ∀ y ∈ seg a z, Relation.ReflTransGen (sameGerm A first y z) a y

theorem first_germs_iff {V : Type w} [AddCommGroup V] [Module κ V]
    {P : T → Module.End κ V}
    (f : FirstGerms A seg first) (idem : ∀ a v, P a (P a v) = P a v)
    (nest : ∀ a b, A.face a b → ∀ v, P a (P b v) = P b v ∧ P b (P a v) = P b v) :
    Consistent A.face seg P ↔ FirstIdentity P first := by
  have same {a b : T} (e : A.cell a = A.cell b) : P a = P b := by
    have ab : A.face a b := subset_closure (e ▸ A.inside a)
    have ba : A.face b a := subset_closure (e.symm ▸ A.inside b)
    exact LinearMap.ext fun v => ((nest b a ba v).1).symm.trans (nest a b ab v).2
  refine ⟨fun c a z => c.first_rule (f.near a z) (f.coface a z), fun h => ⟨idem,nest,?_⟩⟩
  intro a z y hy
  have aux : ∀ b, Relation.ReflTransGen (sameGerm A first y z) b y →
      ∀ v, P z (P y (P b v)) = P z (P b v) := by
    intro b path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro v
      rw [idem]
    | @head a b step _ ih =>
      intro v
      have eqy : P y (P a v) = P y (P b (P (first a y) v)) := by
        rw [(nest b _ step.2 v).1,h a y v]
      have eqz : P z (P a v) = P z (P b (P (first a y) v)) := by
        rw [(nest b _ step.2 v).1,h a z v,same step.1]
      rw [eqy,ih,← eqz]
  exact aux a (f.finite a z y hy)

namespace CutStep
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G T] [T2Space G] [TotallyDisconnectedSpace G] [ContinuousConstSMul G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b) (hs : s < b)

theorem consistent_germs {S : Strata T}
    (cells : FirstGerms S seg first) (same : ∀ x, first x x = x)
    (inc : ∀ x y, S.face x y → A.LiesOver s x y) (line : A.Lines s first) :
    Consistent S.face seg (A.purified hs) := by
  rw [first_germs_iff cells (fun x => (A.central_new hs x).idem)
    (fun x y h => A.nested hs (inc x y h))]
  intro x z v
  by_cases he : x = z
  · subst z; rw [same]
  have h := inc x _ (cells.coface x z)
  let _ : CompactSpace (A.K x s) := isCompact_iff_compactSpace.mp (A.compact x s)
  let _ : CompactSpace (A.K z s) := isCompact_iff_compactSpace.mp (A.compact z s)
  have mid := A.central_new hs (first x z)
  refine (A.layer x hs).first_at (A.layer z hs) (A.units x s) (A.units z s) A.smooth
    (Y := A.purified hs (first x z))
    (fun g => mid.equivariant ⟨g.val,A.le_group h g.property⟩)
    (A.nested hs h) mid.idem ?_ v
  intro e
  obtain ⟨D,sub,left,right⟩ := line x z he e.i e.j e.old_product
  obtain ⟨ne,into⟩ := left e.M e.left e.old_left e.pure_left
  refine ⟨D,ne,right e.N e.right e.old_right e.pure_right,?_,
    fun g hg => mid.equivariant ⟨g,sub hg⟩⟩
  rw [A.image_new]
  exact into


end CutStep
end CuspidalInduction
