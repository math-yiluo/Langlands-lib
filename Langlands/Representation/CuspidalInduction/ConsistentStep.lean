import Langlands.Representation.CuspidalInduction.TwoMeans
import Langlands.Representation.CuspidalInduction.FirstCell
/-! The first-cell criterion for a purified family. Isolate the geometric
line and its representation data from both projections and witnesses of
failure. The endpoint data can be constructed before considering any
hypothetical counterexample vector. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

def LiesOver (s : ℝ≥0) (x y : T) : Prop :=
  ∃ C : Set T, x ∈ closure C ∧ ∀ t ∈ C, A.K t s = A.K y s ∧ A.incident t = A.incident y

omit [IsTopologicalGroup G] in
theorem le_group {s : ℝ≥0} {x y : T} (h : A.LiesOver s x y) : A.K x s ≤ A.K y s := by
  obtain ⟨C,hx,hc⟩ := h
  have ht : Tendsto (fun t : T => (t,s)) (𝓝 x) (𝓝 (x,s)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  obtain ⟨t,mem,le⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (ht.eventually (A.nearby (x,s)))).exists
  exact le.1.trans (hc t mem).1.le

/-- The chosen apartment may depend on the two incident old cells, but
not on the constituent or the vector. The factor at the first cell
commutes with Y automatically because its group lies there. -/
def Lines (s : ℝ≥0) (first : T → T → T) : Prop :=
  ∀ x z, x ≠ z → ∀ i : A.incident x, ∀ j : A.incident z,
    (∃ v, A.R (A.top j.val) (A.R (A.top i.val) v) ≠ 0) →
    ∃ D : LineGroups π (A.K x s) (A.K z s),
      D.U.H ≤ A.K (first x z) s ∧
      (∀ M : Subrepresentation (π.comp (A.K x s).subtype), IsAtom M →
        M.toSubmodule ≤ (A.R (A.top i.val)).range →
        M.toSubmodule ≤ (A.pair x s i.val).space →
        (∃ w ∈ M, w ∈ fixedVectors π D.Qx.H ∧ w ≠ 0) ∧
          ∀ v ∈ M, v ∈ fixedVectors π D.Qx.H → D.U.avg v ∈ A.value (first x z) s) ∧
      (∀ N : Subrepresentation (π.comp (A.K z s).subtype), IsAtom N →
        N.toSubmodule ≤ (A.R (A.top j.val)).range →
        N.toSubmodule ≤ (A.pair z s j.val).space →
        ∃ w ∈ N, w ∈ fixedVectors π D.Uz.H ∧ w ≠ 0)

variable [T2Space G] [TotallyDisconnectedSpace G] [ContinuousConstSMul G T]
    {s : ℝ≥0} (hs : s < b)

theorem nested {x y : T} (h : A.LiesOver s x y) (v : V) :
    A.purified hs x (A.purified hs y v) = A.purified hs y v ∧
      A.purified hs y (A.purified hs x v) = A.purified hs y v := by
  obtain ⟨_,hx,hc⟩ := h
  exact A.face_new hs hx hc v

theorem consistent {face : T → T → Prop} {seg : T → T → Set T} {first : T → T → T}
    (cells : FirstCells face seg first) (same : ∀ x, first x x = x)
    (inc : ∀ x y, face x y → A.LiesOver s x y) (line : A.Lines s first) :
    Consistent face seg (A.purified hs) := by
  rw [first_iff cells (fun x => (A.central_new hs x).idem)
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

end CuspidalInduction.CutStep
