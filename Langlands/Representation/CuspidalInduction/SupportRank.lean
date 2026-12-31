import Langlands.Representation.CuspidalInduction.Strata
/-! Dimension under subdivision, at a positive cutoff and above the
minimum. The density requirement is relative to individual old cells. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d

namespace Strata
variable {T : Type v} [TopologicalSpace T] {S R : Set T} (A B : Strata T)

structure Refined : Prop where
  carrier : ∀ x, B.cell x ⊆ A.cell x
  le : ∀ x, B.grade x ≤ A.grade x
  dense : ∀ x, ∀ O : Set T, IsOpen O → x ∈ O →
    ∃ y ∈ O, y ∈ A.cell x ∧ B.grade y = A.grade x

theorem dim_le (h : A.Refined B) (sub : R ⊆ S) (r : R.Nonempty) :
    B.dim R ≤ A.dim S := by
  obtain ⟨x,hx,e⟩ := B.high R r
  exact e.ge.trans ((h.le x).trans (A.le S (sub hx)))

theorem dim_same (h : A.Refined B) (sub : R ⊆ S)
    {c : Set T} (hc : c ∈ A.top S) {O : Set T} (op : IsOpen O)
    (ne : (O ∩ c).Nonempty) (hit : O ∩ c ⊆ R) : B.dim R = A.dim S := by
  have upper := A.dim_le B h sub (ne.mono hit)
  obtain ⟨x,hx,hc'⟩ := ne
  obtain ⟨same,g⟩ := A.at_top _ hc hc'
  obtain ⟨y,hy,inCell,e⟩ := h.dense x O op hx
  exact le_antisymm upper ((e.trans g).ge.trans (B.le R (hit ⟨hy,same ▸ inCell⟩)))

theorem top_survivor (h : A.Refined B) (sub : R ⊆ S) (ne : R.Nonempty)
    (high : A.dim S ≤ B.dim R) :
    ∃ x ∈ R, A.grade x = A.dim S ∧ B.grade x = A.grade x := by
  obtain ⟨x,hx,e⟩ := B.high R ne
  have a := A.le S (sub hx)
  have b := (h.le x).trans a
  have c := high.trans e.ge
  exact ⟨x,hx,le_antisymm a (c.trans (h.le x)),le_antisymm (h.le x) (a.trans c)⟩

end Strata

namespace CutStep
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

def active (s : ℝ≥0) := {x | A.value x s ≠ ⊥}

theorem active_sub {s : ℝ≥0} (hs : s < b) : A.active s ⊆ Function.support A.old := by
  intro x hx eq
  have h := A.downward x hs
  rw [eq,LinearMap.range_zero] at h
  exact hx (bot_unique h)

theorem support_eq [T2Space G] [TotallyDisconnectedSpace G] {s : ℝ≥0} (hs : s < b) :
    Function.support (A.purified hs) = A.active s := by
  ext x
  change A.purified hs x ≠ 0 ↔ A.value x s ≠ ⊥
  simp only [← A.image_new hs,ne_eq,LinearMap.range_eq_bot]

theorem dim_above [ContinuousConstSMul G T] {Z : Type (max u uk)} [AddCommGroup Z] [Module κ Z]
    {ρ : Representation κ G Z} (A : CutStep ρ T X I b) (old new : Strata T)
    (cover : A.tops = old.top (Function.support A.old)) (sub : old.Refined new)
    (least : IsLeast A.levels A.first) {t : ℝ≥0} (lt : A.first < t) (ht : t < b) :
    new.dim (A.active t) = old.dim (Function.support A.old) := by
  obtain ⟨i,O,op,ne,hit⟩ := A.above least lt ht
  have h : A.region (A.top i) ∈ old.top (Function.support A.old) := by
    rw [← cover];exact ⟨i,rfl⟩
  exact old.dim_same new sub (A.active_sub ht) h op ne fun _ hx => hit _ hx

end CutStep
end CuspidalInduction
