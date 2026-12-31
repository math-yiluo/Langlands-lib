import Langlands.Representation.CuspidalInduction.Purified
/-! Nonvanishing tests and persistence along an incident old cell. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

theorem Factors.alive (D : Factors π) (W : Submodule κ V) :
    D.spaceOn W ≠ ⊥ ↔ D.survives W := by
  constructor
  · intro ht
    by_contra kill
    apply ht
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨g,_,_,⟨w,hw,rfl⟩,rfl⟩
    have e : D.U.avg (D.Q.avg w) = 0 := by_contra fun hn => kill ⟨w,hw,hn⟩
    rw [LinearMap.comp_apply,e,map_zero]
    exact zero_mem _
  · rintro ⟨w,hw,hne⟩ eq
    apply hne
    apply (Submodule.mem_bot κ).mp
    rw [← eq]
    exact hull.contains _ _ _ (show D.U.avg (D.Q.avg w) ∈ D.imageOn W from ⟨w,hw,rfl⟩)

namespace CutStep
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

theorem witness (x : T) (s : ℝ≥0) :
    A.value x s ≠ ⊥ ↔ ∃ i : A.incident x,
      (A.pair x s i.val).spaceOn (A.R (A.top i.val)).range ≠ ⊥ := by
  constructor
  · intro ne
    by_contra! h
    apply ne
    exact bot_unique (iSup_le fun i => (h i).le)
  · rintro ⟨i,hi⟩ e
    apply hi
    apply bot_unique
    rw [← e]
    exact le_iSup (fun j : A.incident x =>
      (A.pair x s j.val).spaceOn (A.R (A.top j.val)).range) i

theorem test (x : T) (s : ℝ≥0) :
    A.value x s ≠ ⊥ ↔ ∃ i : A.incident x,
      (A.pair x s i.val).survives (A.R (A.top i.val)).range := by
  rw [A.witness]
  exact exists_congr fun i => Factors.alive _ _

variable [ContinuousConstSMul G T]

theorem opening {x : T} {s t : ℝ≥0} (st : s < t) (ht : t < b)
    (hx : A.value x s ≠ ⊥) :
    ∃ i : A.incident x, ∀ᶠ y in 𝓝 x, y ∈ A.region (A.top i.val) → A.value y t ≠ ⊥ := by
  obtain ⟨i,hi⟩ := (A.witness x s).mp hx
  refine ⟨i,?_⟩
  filter_upwards [A.across x s t st] with y hy
  intro mem kill
  have le : (A.pair x s i.val).spaceOn (A.R (A.top i.val)).range ≤ A.value y t :=
    (A.pair x s i.val).smallerOn (A.pair y t i.val)
      (inf_le_inf_left _ hy.1) (inf_le_inf_left _ hy.1)
      ((A.layer x (st.trans ht)).stable_old i)
      ((A.layer y ht).incl ⟨i.val,subset_closure mem⟩)
      (fun _ hg => A.stable y ht _ (hy.2 hg))
  exact hi (bot_unique (le.trans kill.le))

theorem open_piece {x : T} {s t : ℝ≥0} (st : s < t) (ht : t < b)
    (hx : A.value x s ≠ ⊥) :
    ∃ (i : I) (O : Set T), IsOpen O ∧ (O ∩ A.region (A.top i)).Nonempty ∧
      ∀ y ∈ O ∩ A.region (A.top i), A.value y t ≠ ⊥ := by
  obtain ⟨i,hi⟩ := A.opening st ht hx
  obtain ⟨O,sub,o,hx'⟩ := mem_nhds_iff.mp hi
  exact ⟨i.val,O,o,(mem_closure_iff.mp i.property O o hx'),fun _ hy => sub hy.1 hy.2⟩

end CutStep
end CuspidalInduction
