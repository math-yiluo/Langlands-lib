import Langlands.Representation.CuspidalInduction.LiftAlong
import Langlands.Representation.CuspidalInduction.SectionRadical

/-! Compare subgroups downstairs and upstairs. A full inverse image
contains the kernel. In the split case the section image selects one
element of each fiber. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable {K : T → Subgroup G} {j : SectionAt q K}

/-- When P holds use the section image, otherwise the full inverse image. -/
structure Lifts (j : SectionAt q K) (P : Prop) (A : Subgroup G) (H : Subgroup E) : Prop where
  mem : ∀ e, e ∈ H ↔ q e ∈ A ∧ (P → e ∈ j.image)
  onto : H.map q = A

namespace Lifts
variable {A B : Subgroup G} {H I : Subgroup E} {P : Prop} (h : Lifts j P A H)

theorem radical {U : Subgroup G} (j : SectionAt q K) (p : SectionAt.Paired K U) :
    Lifts j True U (j.above p) :=
  ⟨fun _ => and_congr_right fun _ => ⟨fun u _ => u,fun u => u trivial⟩,j.projects p⟩

theorem atLevel [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r)) (onto : Function.Surjective q)
    (x : T) (s : ℝ≥0) : Lifts j (r ≤ s) (D.K x s) (level D j x s) :=
  ⟨level_mem D j x s,projects D j x s onto⟩

include h
theorem proj {e : E} (he : e ∈ H) : q e ∈ A := ((h.mem e).mp he).1

theorem get {a : G} (ha : a ∈ A) : ∃ e ∈ H, q e = a :=
  show a ∈ H.map q by rw [h.onto];exact ha

theorem mono (i : Lifts j P B I) (ab : A ≤ B) : H ≤ I := by
  intro a ha
  exact (i.mem a).mpr ⟨ab (h.proj ha),((h.mem a).mp ha).2⟩

theorem restrict (le : B ≤ A) : Lifts j P B (B.comap q ⊓ H) := by
  constructor
  · intro e
    rw [Subgroup.mem_inf,Subgroup.mem_comap,h.mem]
    exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,le v.1,v.2⟩⟩
  ext b
  constructor
  · rintro ⟨e,he,rfl⟩
    exact he.1
  intro hb
  obtain ⟨e,he,rfl⟩ := h.get (le hb)
  exact ⟨e,⟨hb,he⟩,rfl⟩

theorem move (i : Lifts j P B I)
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    {e : E} (m : MovesGroup (q e) A B) : MovesGroup e H I := by
  intro a
  rw [h.mem,i.mem,map_mul,map_mul,map_inv,← m (q a)]
  apply and_congr_right
  intro _
  constructor
  · exact fun u hp => j.conjugate e a (u hp) (stable _)
  intro u hp
  simpa [mul_assoc] using j.conjugate e⁻¹ _ (u hp) (stable _)

omit h
variable (a : Lifts j True A H)
include a

theorem in_image {e : E} (he : e ∈ H) : e ∈ j.image := ((a.mem e).mp he).2 trivial

theorem inj : Set.InjOn q (H : Set E) :=
  fun _ he _ hf => j.injective (a.in_image he) (a.in_image hf)

theorem enter (i : Lifts j P B I) {e : E} (he : e ∈ H) (hb : q e ∈ B) : e ∈ I :=
  (i.mem e).mpr ⟨hb,fun _ => a.in_image he⟩

theorem inter (i : Lifts j P B I) : Lifts j True (A ⊓ B) (H ⊓ I) := by
  constructor
  · intro e
    exact ⟨fun u => ⟨⟨a.proj u.1,i.proj u.2⟩,fun _ => a.in_image u.1⟩,fun u =>
      ⟨(a.mem _).mpr ⟨u.1.1,u.2⟩,(i.mem _).mpr ⟨u.1.2,fun _ => u.2 trivial⟩⟩⟩
  ext g
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨a.proj he.1,i.proj he.2⟩
  intro hg
  obtain ⟨e,he,rfl⟩ := a.get hg.1
  exact ⟨e,⟨he,a.enter i he hg.2⟩,rfl⟩

theorem compact [IsTopologicalGroup G] [IsTopologicalGroup E]
    (op : ∀ x, IsOpen (K x : Set G)) (pa : SectionAt.Paired K A)
    (cp : IsCompact (A : Set G)) : IsCompact (H : Set E) := by
  have eq : H = j.above pa := le_antisymm (a.mono (radical j pa) le_rfl)
    ((radical j pa).mono a le_rfl)
  rw [eq,← j.over_range]
  have := isCompact_iff_compactSpace.mp cp
  exact isCompact_range (j.over_lift pa op).1

end Lifts
end CuspidalInduction.Cover
