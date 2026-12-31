import Langlands.Representation.CuspidalInduction.SectionSupport
import Langlands.Representation.CuspidalInduction.CoverLevel

/-! Neighborhoods and compactness for the full-preimage and split
pieces of the lifted filtration, including the interface at r. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r))

variable [IsTopologicalGroup E] [T2Space E] (hp : Extension q)
include hp in
theorem level_open (x : T) (s : ℝ≥0) : IsOpen (level D j x s : Set E) := by
  have op : IsOpen ((D.K x s).comap q : Set E) :=
    (D.isOpen x s).preimage hp.cont
  have ran : IsOpen ((j.lift x).range : Set E) :=
    j.open_range hp x (D.isOpen x r)
  unfold level
  split
  · exact op.inter ran
  exact op

include hp in
theorem level_compact (x : T) (s : ℝ≥0) :
    IsCompact (level D j x s : Set E) :=
  ((proper hp).isCompact_preimage (D.compact x s)).of_isClosed_subset
    ((level D j x s).isClosed_of_isOpen (level_open D j hp x s))
    (fun e he => ((level_mem D j x s e).mp he).1)

include hp in
theorem level_basis (x : T) :
    (𝓝 (1 : E)).HasBasis (fun _ : ℝ≥0 => True) (fun s => (level D j x s : Set E)) := by
  constructor
  intro S
  constructor
  · intro hs
    have hx : (j.lift x) ⁻¹' S ∈ 𝓝 (1 : D.K x r) :=
      (j.cont x).continuousAt (by rw [map_one];exact hs)
    obtain ⟨O,ho,h⟩ := (mem_nhds_subtype _ _ _).mp hx
    obtain ⟨s,_,hs⟩ := (D.basis x).mem_iff.mp ho
    refine ⟨max s r,trivial,?_⟩
    intro e he
    obtain ⟨p,u⟩ := (level_mem D j _ _ _).mp he
    let a : D.K x r := ⟨q e,D.antitone x (le_max_right _ _) p⟩
    rw [j.unique (u (le_max_right _ _)) a rfl]
    exact h (a := a) (hs (D.antitone x (le_max_left _ _) p))
  rintro ⟨s,_,h⟩
  exact Filter.mem_of_superset ((level_open D j hp x s).mem_nhds (Subgroup.one_mem _)) h

omit [IsTopologicalGroup E] [T2Space E] in
theorem level_near (p : T × ℝ≥0) : ∀ᶠ b in 𝓝 p,
    level D j p.1 p.2 ≤ level D j b.1 b.2 ∧
      level D j b.1 b.2 ≤ (MulAction.stabilizer G p.1).comap q := by
  have cut : ∀ᶠ b in 𝓝 p, r ≤ b.2 → r ≤ p.2 := by
    by_cases h : r ≤ p.2
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(continuous_snd.tendsto p).eventually (gt_mem_nhds (lt_of_not_ge h))]
      with b hb
    exact fun hr => (not_lt_of_ge hr hb).elim
  filter_upwards [cut,D.nearby p] with b hs H
  constructor
  · intro e he
    rw [level_mem] at he ⊢
    exact ⟨H.1 he.1,fun t => he.2 (hs t)⟩
  exact fun e he => H.2 ((level_mem D j _ _ e).mp he).1

omit [IsTopologicalGroup E] [T2Space E] in
theorem level_across (x : T) (s t : ℝ≥0) (st : s < t) :
    ∀ᶠ y in 𝓝 x, level D j y t ≤ level D j x s ∧
      level D j x s ≤ (MulAction.stabilizer G y).comap q := by
  filter_upwards [D.across x s t st] with y H
  constructor
  · intro e he
    rw [level_mem] at he ⊢
    exact ⟨H.1 he.1,fun rs => he.2 (rs.trans st.le)⟩
  exact fun e he => H.2 ((level_mem D j _ _ e).mp he).1

end CuspidalInduction.Cover
