import Langlands.Representation.CuspidalInduction.Projector
/-! A natural projection that is scalar on simples selects precisely the sum
of all their copies. The complementary kernel is characterized the same way. -/
noncomputable section
namespace CuspidalInduction.Components
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

def part (keep : S κ G → Prop) (N : S κ G) : Submodule κ N :=
  ⨆ (T : S κ G) (_ : T.IsIrreducible) (_ : keep T) (f : T ⟶ N),
    (hom f).toLinearMap.range

variable {keep : S κ G → Prop} {N T : S κ G}

theorem include_copy (irr : T.IsIrreducible) (ht : keep T) (f : T ⟶ N) (x : T) :
    hom f x ∈ part keep N := by
  unfold part
  apply Submodule.mem_iSup_of_mem T
  apply Submodule.mem_iSup_of_mem irr
  apply Submodule.mem_iSup_of_mem ht
  exact Submodule.mem_iSup_of_mem f ⟨x,rfl⟩

theorem least {W : Submodule κ N}
    (h : ∀ (T : S κ G), T.IsIrreducible → keep T → ∀ f : T ⟶ N, ∀ x, hom f x ∈ W) :
    part keep N ≤ W := by
  refine iSup_le fun T => iSup_le fun hi => iSup_le fun hk => iSup_le fun f => ?_
  rintro _ ⟨x,rfl⟩
  exact h T hi hk f x

theorem part_mono {more : S κ G → Prop}
    (h : ∀ T, T.IsIrreducible → keep T → more T) : part keep N ≤ part more N :=
  least fun T hi hk f x => include_copy hi (h T hi hk) f x

theorem stable (g : G) {v : N} (h : v ∈ part keep N) : N.representation g v ∈ part keep N := by
  suffices le : part keep N ≤ (part keep N).comap (N.representation g) from le h
  apply least
  intro T hi hk f x
  change N.representation g (hom f x) ∈ part keep N
  rw [← (hom f).isIntertwining _ _ g x]
  exact include_copy hi hk f _

structure Selector (keep : S κ G → Prop) where
  act : ∀ N : S κ G, Module.End κ N
  compatible : ∀ {N M : S κ G} (f : N ⟶ M) (x : N), hom f (act N x) = act M (hom f x)
  yes : ∀ T : S κ G, T.IsIrreducible → keep T → ∀ x, act T x = x
  no : ∀ T : S κ G, T.IsIrreducible → ¬keep T → ∀ x, act T x = 0

namespace Selector
variable (p : Selector keep)

theorem fixes {v : N} (h : v ∈ part keep N) : p.act N v = v := by
  suffices le : part keep N ≤ LinearMap.eqLocus (p.act N) LinearMap.id from le h
  apply least
  intro T hi ht f x
  change p.act N (hom f x) = hom f x
  rw [← p.compatible,p.yes T hi ht]

theorem kills {v : N} (h : v ∈ part (fun T => ¬keep T) N) : p.act N v = 0 := by
  suffices le : part (fun T => ¬keep T) N ≤ LinearMap.ker (p.act N) from le h
  apply least
  intro T hi ht f x
  change p.act N (hom f x) = 0
  rw [← p.compatible,p.no T hi ht,map_zero]

variable [IsTopologicalGroup G] [CompactSpace G] (hG : InvertibleProOrder κ G)
include hG

theorem range (N : S κ G) : (p.act N).range = part keep N := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine test_map N hG (p.act N) _ ?_ v
    intro T hi f x
    rw [← p.compatible]
    by_cases hk : keep T
    · exact include_copy hi hk f _
    · rw [p.no _ hi hk,map_zero]
      exact Submodule.zero_mem _
  exact fun v hv => ⟨v,p.fixes hv⟩

theorem ker (N : S κ G) : LinearMap.ker (p.act N) = part (fun T => ¬ keep T) N := by
  apply le_antisymm
  · intro v hv
    have e := LinearMap.mem_ker.mp hv
    have h : ((LinearMap.id : Module.End κ N) - p.act N) v ∈ part (fun T => ¬ keep T) N := by
      refine test_map N hG ((LinearMap.id : Module.End κ N) - p.act N) _ ?_ v
      intro T hi f x
      rw [LinearMap.sub_apply,LinearMap.id_apply,← p.compatible]
      by_cases ht : keep T
      · rw [p.yes _ hi ht,sub_self]
        exact Submodule.zero_mem _
      · rw [p.no _ hi ht,map_zero,sub_zero]
        exact include_copy (keep := fun T => ¬ keep T) hi ht f x
    rwa [LinearMap.sub_apply,LinearMap.id_apply,e,sub_zero] at h
  exact fun _ h => p.kills h

theorem idem (v : N) : p.act N (p.act N v) = p.act N v :=
  p.fixes ((p.range hG N) ▸ (show p.act N v ∈ LinearMap.range (p.act N) from ⟨v,rfl⟩))

theorem unique (q : Selector keep) (N : S κ G) : p.act N = q.act N := by
  apply Components.ext N hG
  intro T hi f x
  rw [← p.compatible,← q.compatible]
  by_cases h : keep T
  · rw [p.yes _ hi h,q.yes _ hi h]
  · rw [p.no _ hi h,q.no _ hi h]

end Selector
end CuspidalInduction.Components
