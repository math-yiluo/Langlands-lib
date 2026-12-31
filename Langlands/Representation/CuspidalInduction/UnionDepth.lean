import Langlands.Representation.CuspidalInduction.AllCarriers
import Langlands.Representation.CuspidalInduction.UnionSection

noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
universe k u v t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type v} [Group E] [TopologicalSpace E] {T : Type t}
    {V : Type w} [AddCommGroup V] [Module κ V]
    {Y : Type z} [AddCommGroup Y] [Module κ Y]
    {q : E →* G} {π : Representation κ E V} {σ : Representation κ E Y}
    {K : T → ℝ≥0 → Subgroup G}

abbrev At (K : T → ℝ≥0 → Subgroup G) (q : E →* G) (s : ℝ≥0) :=
  UnionSection q (fun x => K x s)

def Present {s : ℝ≥0} (j : At K q s) (π : Representation κ E V) : Prop :=
  ∃ x, ∃ v : V, v ≠ 0 ∧ ∀ a : K x s, π (j.value (intoDomain x a)) v = v

def levelsAt (K : T → ℝ≥0 → Subgroup G) (q : E →* G)
    (π : Representation κ E V) : Set ℝ≥0 :=
  {s | ∃ j : At K q s, Present (K := K) j π}

def coverDepth (K : T → ℝ≥0 → Subgroup G) (q : E →* G)
    (π : Representation κ E V) : ℝ≥0 := sInf (levelsAt K q π)

def DepthLaw (K : T → ℝ≥0 → Subgroup G) (q : E →* G)
    (π : Representation κ E V) : Prop :=
  IsLeast (levelsAt K q π) (coverDepth K q π) ∧
    ∀ s, ∀ j l : At K q s, Present (K := K) j π → Present (K := K) l π → j = l

variable {s r : ℝ≥0}

theorem present_iff (j : At K q s) :
    Present (K := K) j π ↔ Appears j.restrict π := Iff.rfl

theorem Present.map {j : At K q s} (a : Present (K := K) j π) (e : π.Equiv σ) :
    Present (K := K) j σ :=
  (show Appears j.restrict π from a).equiv e

theorem iso_levels (K : T → ℝ≥0 → Subgroup G) (q : E →* G) (e : π.Equiv σ) :
    levelsAt K q π = levelsAt K q σ := by
  ext s
  exact ⟨fun ⟨j,h⟩ => ⟨j,h.map e⟩,fun ⟨j,h⟩ => ⟨j,h.map e.symm⟩⟩

theorem iso_depth (K : T → ℝ≥0 → Subgroup G) (q : E →* G) (e : π.Equiv σ) :
    coverDepth K q π = coverDepth K q σ := congrArg sInf (iso_levels K q e)

theorem DepthLaw.unique (h : DepthLaw K q π) :
    ∃! j : At K q (coverDepth K q π), Present (K := K) j π := by
  obtain ⟨j,hj⟩ := h.1.1
  exact ⟨j,hj,fun l hl => h.2 _ l j hl hj⟩

theorem DepthLaw.transport (h : DepthLaw K q π) (e : π.Equiv σ)
    {j l : At K q s} (hj : Present (K := K) j π) (hl : Present (K := K) l σ) :
    j = l := h.2 s j l hj (hl.map e.symm)

variable [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)

theorem levels_eq (q : E →* G) (π : Representation κ E V) :
    levelsAt D.K q π = splittingLevels D q π := by
  ext s
  constructor
  · exact fun ⟨j,hj⟩ => ⟨j.restrict,hj⟩
  rintro ⟨j,hj⟩
  exact ⟨j.glue,(occurs_iff j π).mp hj⟩

theorem present_deeper (rs : r ≤ s) {j : At D.K q r} (hj : Present (K := D.K) j π) :
    ∃ l : At D.K q s, Present (K := D.K) l π ∧
      ∀ x, ∀ a : D.K x s, l.value (intoDomain x a) =
        j.value (intoDomain x (Subgroup.inclusion (D.antitone x rs) a)) := by
  let k : SectionAt q (fun x => D.K x s) :=
    j.restrict.restrict id (fun x => D.antitone x rs)
  refine ⟨k.glue,(occurs_iff k π).mp ?_,fun x a => k.evaluate x a⟩
  obtain ⟨x,v,hv,fix⟩ := hj
  exact ⟨x,v,hv,fun a => fix (Subgroup.inclusion (D.antitone x rs) a)⟩

theorem levels_interval (h : DepthLaw D.K q π) :
    levelsAt D.K q π = Set.Ici (coverDepth D.K q π) := by
  ext s
  refine ⟨fun hs => h.1.2 hs,fun hs => ?_⟩
  obtain ⟨j,hj⟩ := h.1.1
  obtain ⟨l,hl,_⟩ := present_deeper D (show coverDepth D.K q π ≤ s from hs) hj
  exact ⟨l,hl⟩

end CuspidalInduction.Cover
