import Langlands.Representation.CuspidalInduction.ThroughLine
/-! From old transport and the geometric line construction to the
consistency axiom on the new system. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b)

def Accessible (s : ℝ≥0) (first : T → T → T) : Prop :=
  ∀ x z, x ≠ z → ∀ i : A.incident x, ∀ j : A.incident z,
    (∃ v, A.R (A.top j.val) (A.R (A.top i.val) v) ≠ 0) →
    ∃ D : A.ThroughLine s (first x z) i j, D.left.OldTransport

theorem lines_of_access {first : T → T → T} (hs : s < b) (h : A.Accessible s first) :
    A.Lines s first := by
  intro x z hx i j hit
  obtain ⟨D,old⟩ := h x z hx i j hit
  exact ⟨D.groups,inf_le_right,D.first hs old,
    fun N simple _ pure => D.right.direction N simple pure⟩

variable [ContinuousConstSMul G T]

theorem preservation {face : T → T → Prop} {seg : T → T → Set T} {first : T → T → T}
    (hs : s < b) (cells : FirstCells face seg first) (same : ∀ x, first x x = x)
    (inc : ∀ x y, face x y → A.LiesOver s x y) (access : A.Accessible s first)
    (fd : ∀ x, FiniteDimensional κ (A.old x).range) :
    Consistent face seg (A.purified hs) ∧ Equivariant π (A.purified hs) ∧
    Refines A.old (A.purified hs) ∧
    (∀ x, Central (π.comp (A.K x s).subtype) (A.purified hs x)) ∧
    (∀ x, FiniteDimensional κ (A.purified hs x).range) :=
  ⟨A.consistent hs cells same inc (A.lines_of_access hs access),A.equiv_new hs,
    A.refines hs,A.central_new hs,A.finite_new hs fd⟩

end CuspidalInduction.CutStep
