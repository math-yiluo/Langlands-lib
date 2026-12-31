import Langlands.Representation.CuspidalInduction.SubgroupLift

/-! Transport a compact product to the cover. Only the two outer
factors have to project injectively. The residual central factor
is automatically retained in the middle. -/
noncomputable section
namespace CuspidalInduction
universe u
variable {G : Type u} [Group G] {U Q L K J H I : Subgroup G} {g m n : G}

theorem MovesGroup.same (hg : g ∈ K) : MovesGroup g K K := by
  intro a
  constructor
  · exact fun ha => K.mul_mem (K.mul_mem hg ha) (K.inv_mem hg)
  intro ha
  simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using
    K.mul_mem (K.inv_mem hg) (K.mul_mem ha hg)

end CuspidalInduction

namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

open Langlands.Parahoric
variable {K : T → Subgroup G} {j : SectionAt q K} {P : Prop}
    {B L U Q : Subgroup G} {H M W R : Subgroup E}

namespace Lifts

variable (b : Lifts j P B H) (l : Lifts j P L M)
    (u : Lifts j True U W) (v : Lifts j True Q R)

def project {P : Prop} {A : Subgroup G} {S : Subgroup E} (f : Lifts j P A S) (a : S) : A :=
  ⟨_,f.proj a.property⟩

omit [TopologicalSpace G] in
theorem part_iff {V : Subgroup B} (eq : V.map B.subtype = U ⊓ B)
    (a : B) : a ∈ V ↔ a.val ∈ U := by
  constructor
  · intro ha
    have m : a.val ∈ V.map B.subtype := ⟨a,ha,rfl⟩
    rw [eq] at m
    exact m.1
  intro ha
  obtain ⟨d,hd,e⟩ := (show a.val ∈ V.map B.subtype by rw [eq];exact ⟨ha,a.property⟩)
  exact (show d = a from Subtype.ext e) ▸ hd

def radicalProj {V : Subgroup B} (eq : V.map B.subtype = U ⊓ B)
    (a : W.subgroupOf H) : V :=
  ⟨b.project a.val,(part_iff eq _).mpr (u.proj a.property)⟩

include b u
theorem radical_surjective {V : Subgroup B} (eq : V.map B.subtype = U ⊓ B)
    (a : V) : ∃ e : W.subgroupOf H, q e.val.val = a.val.val := by
  obtain ⟨e,he,ep⟩ := u.get ((part_iff eq _).mp a.property)
  exact ⟨⟨⟨e,u.enter b he (ep.symm ▸ a.val.property)⟩,he⟩,ep⟩

theorem radical_closed [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]
    [CompactSpace B] (op : ∀ x, IsOpen (K x : Set G)) (p : SectionAt.Paired K U)
    {V : Subgroup B} (eq : V.map B.subtype = U ⊓ B) (c : IsClosed (V : Set B)) :
    IsClosed (W.subgroupOf H : Set H) := by
  have cp : IsCompact (↑(U ⊓ B) : Set G) := by
    rw [← eq]
    exact c.isCompact.image (continuous_subtype_val (p := fun z : G => z ∈ B))
  have ci := (u.inter b).compact op (fun a ha d hd => p a ha.1 d hd.1) cp
  have e : (W.subgroupOf H : Set H) = Subtype.val ⁻¹' (↑(W ⊓ H) : Set E) := by
    ext a
    exact ⟨fun t => ⟨t,a.property⟩,fun t => t.1⟩
  rw [e]
  exact ci.isClosed.preimage continuous_subtype_val

include l in
theorem radical_norm {V : Subgroup B} (eq : V.map B.subtype = U ⊓ B)
    {le : L ≤ B} (norm : ∀ a : L, Subgroup.inclusion le a ∈ Subgroup.normalizer (V : Set B))
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    (m : M) : Subgroup.inclusion (l.mono b le) m ∈
      Subgroup.normalizer (W.subgroupOf H : Set H) := by
  have hm := Subgroup.mem_normalizer_iff.mp (norm (l.project m))
  have mv : MovesGroup (q m.val) (U ⊓ B) (U ⊓ B) := by
    intro a
    have mvb : MovesGroup (q m.val) B B := MovesGroup.same (le (l.proj m.property))
    rw [Subgroup.mem_inf,Subgroup.mem_inf,← mvb a]
    apply and_congr_left
    intro ha
    exact ((part_iff eq ⟨a,ha⟩).symm.trans (hm _)).trans (part_iff eq _)
  have lifted := (u.inter b).move (u.inter b) stable (e := m.val) mv
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  exact ⟨fun ha => ((lifted a.val).mp ⟨ha,a.property⟩).1,
    fun ha => ((lifted a.val).mpr ⟨ha,H.mul_mem (H.mul_mem (l.mono b le m.property)
      a.property) (H.inv_mem (l.mono b le m.property))⟩).1⟩

end Lifts
end CuspidalInduction.Cover
