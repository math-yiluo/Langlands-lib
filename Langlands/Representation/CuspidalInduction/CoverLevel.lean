import Langlands.Representation.CuspidalInduction.SectionImage


/-! A filtration for a fixed occurring splitting. Below its depth r
take the full preimage. At and above r use the split strict subgroups.
The weak subgroup at r still contains the full kernel. This convention
recovers a neighborhood basis upstairs, even for a wild kernel. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r))

open Classical in
def level (x : T) (s : ℝ≥0) : Subgroup E :=
  if r ≤ s then (D.K x s).comap q ⊓ (j.lift x).range else (D.K x s).comap q

open Classical in
def closedLevel (x : T) (s : ℝ≥0) : Subgroup E :=
  if r < s then (D.J x s).comap q ⊓ (j.lift x).range else (D.J x s).comap q

theorem image_iff (x : T) (e : E) (he : q e ∈ D.K x r) :
    e ∈ (j.lift x).range ↔ e ∈ j.image :=
  ⟨fun h => ⟨x,h⟩,fun h => ⟨⟨_,he⟩,(j.unique h ⟨_,he⟩ rfl).symm⟩⟩

theorem level_mem (x : T) (s : ℝ≥0) (e : E) :
    e ∈ level D j x s ↔ q e ∈ D.K x s ∧ (r ≤ s → e ∈ j.image) := by
  unfold level
  split
  next h =>
    rw [Subgroup.mem_inf,Subgroup.mem_comap]
    exact and_congr_right fun he => (image_iff D j x e (D.antitone x h he)).trans
      ⟨fun t _ => t,fun t => t h⟩
  next h => simp [h]

theorem closed_mem (x : T) (s : ℝ≥0) (e : E) :
    e ∈ closedLevel D j x s ↔ q e ∈ D.J x s ∧ (r < s → e ∈ j.image) := by
  unfold closedLevel
  split
  next h =>
    rw [Subgroup.mem_inf,Subgroup.mem_comap]
    exact and_congr_right fun he =>
      (image_iff D j x e ((D.strict x r _).mpr ⟨s,h,he⟩)).trans
        ⟨fun t _ => t,fun t => t h⟩
  next h => simp [h]

theorem level_eq (x : T) : level D j x r = (j.lift x).range := by
  ext e
  rw [level_mem]
  constructor
  · exact fun h => (image_iff D j x e h.1).mpr (h.2 le_rfl)
  rintro ⟨a,rfl⟩
  exact ⟨by rw [j.proj];exact a.property,fun _ => j.image_lift _⟩

theorem projects (x : T) (s : ℝ≥0) (onto : Function.Surjective q) :
    (level D j x s).map q = D.K x s := by
  ext g
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ((level_mem D j _ _ _).mp he).1
  intro hg
  by_cases h : r ≤ s
  · let a : D.K x r := ⟨g,D.antitone x h hg⟩
    exact ⟨j.lift x a,(level_mem D j _ _ _).mpr ⟨by rw [j.proj];exact hg,
      fun _ => j.image_lift a⟩,j.proj x a⟩
  obtain ⟨e,rfl⟩ := onto g
  exact ⟨e,(level_mem D j _ _ _).mpr ⟨hg,fun hn => (h hn).elim⟩,rfl⟩

theorem monotone_weak (x : T) : Antitone (closedLevel D j x) := by
  intro s t st e he
  rw [closed_mem] at he ⊢
  exact ⟨D.weak x st he.1,fun rs => he.2 (rs.trans_le st)⟩

theorem strict_iff (x : T) (s : ℝ≥0) (e : E) :
    e ∈ level D j x s ↔ ∃ t > s, e ∈ closedLevel D j x t := by
  rw [level_mem,D.strict]
  constructor
  · rintro ⟨⟨u,su,hu⟩,a⟩
    by_cases rs : r ≤ s
    · exact ⟨u,su,(closed_mem D j _ _ _).mpr ⟨hu,fun _ => a rs⟩⟩
    exact ⟨min u r,lt_min su (lt_of_not_ge rs),
      (closed_mem D j _ _ _).mpr ⟨D.weak x (min_le_left _ _) hu,
        fun h => (not_lt_of_ge (min_le_right _ _) h).elim⟩⟩
  rintro ⟨t,st,ht⟩
  rw [closed_mem] at ht
  exact ⟨⟨t,st,ht.1⟩,fun h => ht.2 (h.trans_lt st)⟩

theorem weak_plateau (x : T) (s : ℝ≥0) (hs : 0 < s) :
    ∃ b < s, ∀ t, b < t → t ≤ s → closedLevel D j x t = closedLevel D j x s := by
  obtain ⟨b,lt,same⟩ := D.left x s hs
  by_cases rs : r < s
  · refine ⟨max b r,max_lt lt rs,fun t bt ts => ?_⟩
    rw [closedLevel,ite_eq_left (lt_of_le_of_lt (le_max_right _ _) bt),closedLevel,
      ite_eq_left rs,same _ (lt_of_le_of_lt (le_max_left _ _) bt) ts]
  refine ⟨b,lt,fun t bt ts => ?_⟩
  rw [closedLevel,ite_eq_right (fun rt => rs (rt.trans_le ts)),closedLevel,ite_eq_right rs,same _ bt ts]

theorem stable {r : ℝ≥0} (g : G) (x : T) :
    ∃ y, MovesGroup g (D.K x r) (D.K y r) :=
  ⟨g • x,D.conj g x r⟩

theorem level_move (e : E) (x : T) (s : ℝ≥0) :
    MovesGroup e (level D j x s) (level D j (q e • x) s) := by
  intro a
  rw [level_mem,level_mem,map_mul,map_mul,map_inv,← D.conj (q e) x s (q a)]
  apply and_congr_right
  intro _
  constructor
  · exact fun h le => j.conjugate e a (h le) (stable D _)
  intro h le
  simpa [mul_assoc] using j.conjugate e⁻¹ _ (h le) (stable D _)

end CuspidalInduction.Cover
