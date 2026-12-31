import Langlands.Representation.CuspidalInduction.Lowering

/-! Closed projection on a truncated depth interval. No convergence of
vectors, finite-dimensional stalks or uniqueness of the chart is assumed. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d e
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

def levels : Set ℝ≥0 := {s | s < b ∧ ∃ x, A.value x s ≠ ⊥}
def first : ℝ≥0 := sInf A.levels

theorem start {x : T} (hl : ∃ r < b, ∀ t, r < t → t < b → A.value x t ≠ ⊥) :
    A.levels.Nonempty := by
  obtain ⟨r,hr,hit⟩ := hl
  obtain ⟨s,hs,hb⟩ := exists_between hr
  exact ⟨s,hb,x,hit s hs hb⟩

variable [ContinuousConstSMul G T]

theorem move_nonzero {x : T} {s : ℝ≥0} (hs : s < b) (g : G)
    (h : A.value x s ≠ ⊥) : A.value (g • x) s ≠ ⊥ := by
  intro e
  apply h
  apply bot_unique
  intro v hv
  have he : π g v ∈ A.value (g • x) s :=
    (A.layer x hs).move _ g (A.moves x _ hs g rfl) hv
  rw [e,Submodule.mem_bot] at he
  simpa [← Module.End.mul_apply,← map_mul] using congrArg (π g⁻¹) he

variable {C : Type e} [TopologicalSpace C] (chart : C → T)
    (cont : Continuous chart) (meets : ∀ x : T, ∃ (g : G) (c : C), g • x = chart c)

include cont in
theorem closed_trunc {r : ℝ≥0} (hr : r < b) :
    IsClosed {p : C × ℝ≥0 | p.2 ≤ r ∧ A.value (chart p.1) p.2 ≠ ⊥} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  rcases le_or_gt p.2 r with le|gt
  · have zero : A.value (chart p.1) p.2 = ⊥ := by_contra fun he => hp ⟨le,he⟩
    have ht : Tendsto (fun q : C × ℝ≥0 => (chart q.1,q.2)) (𝓝 p) (𝓝 (chart p.1,p.2)) :=
      ((cont.comp continuous_fst).prodMk continuous_snd).tendsto p
    exact (ht.eventually (A.variation _ (le.trans_lt hr))).mono fun _ sub v =>
      v.2 (bot_unique (sub.trans zero.le))
  · exact ((continuous_snd.tendsto p).eventually_const_lt gt).mono fun _ hq v =>
      hq.not_ge v.1

variable [CompactSpace C]
include cont meets in
theorem closed_levels {r : ℝ≥0} (hr : r < b) :
    IsClosed (A.levels ∩ Set.Iic r) := by
  have e : Prod.snd '' {p : C × ℝ≥0 | p.2 ≤ r ∧ A.value (chart p.1) p.2 ≠ ⊥} =
      A.levels ∩ Set.Iic r := by
    ext t
    constructor
    · rintro ⟨⟨c,s⟩,⟨hs,hx⟩,rfl⟩
      exact ⟨⟨hs.trans_lt hr,chart c,hx⟩,hs⟩
    · rintro ⟨⟨ht,x,hx⟩,hle⟩
      obtain ⟨g,c,hg⟩ := meets x
      exact ⟨(c,t),⟨hle,hg ▸ A.move_nonzero ht g hx⟩,rfl⟩
  rw [← e]
  exact isClosedMap_snd_of_compactSpace _ (A.closed_trunc chart cont hr)

include cont meets in
theorem attained (hne : A.levels.Nonempty) : IsLeast A.levels A.first := by
  obtain ⟨r,hr⟩ := hne
  have low := (A.closed_levels chart cont meets hr.1).isLeast_csInf ⟨r,hr,Set.mem_Iic.mpr le_rfl⟩
    ⟨0,fun _ _ => bot_le⟩
  have all : IsLeast A.levels (sInf (A.levels ∩ Set.Iic r)) := by
    refine ⟨low.1.1,fun s hs => ?_⟩
    rcases le_total s r with e|e
    · exact low.2 ⟨hs,e⟩
    · exact le_trans low.1.2 e
  unfold first
  rw [all.csInf_eq]
  exact all

theorem threshold (least : IsLeast A.levels A.first) {t : ℝ≥0} (ht : t < b) :
    (∃ x, A.value x t ≠ ⊥) ↔ A.first ≤ t := by
  refine ⟨fun hx => least.2 ⟨ht,hx⟩,fun h => ?_⟩
  obtain ⟨x,hx⟩ := least.1.2
  exact ⟨x,fun e => hx (bot_unique ((A.increase h ht x).trans e.le))⟩

theorem above (least : IsLeast A.levels A.first) {t : ℝ≥0} (st : A.first < t) (ht : t < b) :
    ∃ (i : I) (O : Set T), IsOpen O ∧ (O ∩ A.region (A.top i)).Nonempty ∧
      ∀ y ∈ O ∩ A.region (A.top i), A.value y t ≠ ⊥ := by
  obtain ⟨x,hx⟩ := least.1.2
  exact A.open_piece st ht hx

omit [ContinuousConstSMul G T] in
theorem obstruction (least : IsLeast A.levels A.first) (x : T) :
    ¬∃ r < A.first, ∀ t, r < t → t < A.first → A.value x t ≠ ⊥ := by
  rintro ⟨r,hr,h⟩
  obtain ⟨t,ht,hs⟩ := exists_between hr
  exact hs.not_ge (least.2 ⟨hs.trans least.1.1,x,h t ht hs⟩)

end CuspidalInduction.CutStep
