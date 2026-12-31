import Langlands.Representation.CuspidalInduction.SectionSupport
import Langlands.Representation.CuspidalInduction.PowerBound
/-! Test a finite set in each relevant radical to obtain one contracting filter. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped Pointwise

variable {G E I : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} {radicals : Set (Subgroup G)}

def WallTest (q : E →* G) (U : I → Subgroup G) (C : Set E) : Prop :=
  ∀ O : I → Set G, (∀ i, O i ∈ 𝓝 1) →
    ∀ W : ∀ i, Finset (U i), ∃ B : Set E, IsCompact B ∧ ∀ e : E,
      (∃ a ∈ B, ∃ z ∈ Subgroup.center E, a*z = e) ∨
      ∃ p : E × E, p.1 * p.2 = e ∧ p.2 ∈ C ∧
        ∃ i, ∀ a ∈ W i, q p.1 * a.val * (q p.1)⁻¹ ∈ O i

theorem escape_of_wall_test {U : I → Subgroup G} {C : Set E}
    (rad : ∀ i, U i ∈ radicals) (hc : IsCompact C) (test : WallTest q U C) :
    Escape q radicals := by
  classical
  intro S far
  let cone (i : I) (O : Set G) (W : Finset (U i)) :=
    {p : E × E | p.1 * p.2 ∈ S ∧ p.2 ∈ C ∧ ∀ a ∈ W, q p.1 * a.val * (q p.1)⁻¹ ∈ O}
  have witness : ∃ i, ∀ O ∈ 𝓝 (1 : G), ∀ W, (cone i O W).Nonempty := by
    by_contra hn
    have fail : ∀ i, ∃ O ∈ 𝓝 (1 : G), ∃ W, ¬ (cone i O W).Nonempty := by
      intro i
      by_contra h'
      exact hn ⟨i,fun O hO W => Classical.byContradiction fun d => h' ⟨O,hO,W,d⟩⟩
    choose O ho W hw using fail
    obtain ⟨B,hB,alt⟩ := test O ho W
    apply far
    refine ⟨B,hB,fun e he => (alt e).resolve_right ?_⟩
    rintro ⟨p,rfl,hc',i,hi⟩
    exact hw i ⟨p,he,hc',hi⟩
  obtain ⟨i,ok⟩ := witness
  let f : Filter (E × E) := {
    sets := {s | ∃ O ∈ 𝓝 (1 : G), ∃ W, cone i O W ⊆ s}
    univ_sets := ⟨_,univ_mem,∅,Set.subset_univ _⟩
    sets_of_superset := by
      rintro _ _ ⟨O,hO,W,h⟩ le
      exact ⟨O,hO,W,h.trans le⟩
    inter_sets := by
      rintro _ _ ⟨O,hO,W,h⟩ ⟨V,hV,A,k⟩
      refine ⟨_,inter_mem hO hV,W ∪ A,?_⟩
      rintro p ⟨hs,hc',all⟩
      exact ⟨h ⟨hs,hc',fun a ha => (all a (Finset.mem_union_left _ ha)).1⟩,
        k ⟨hs,hc',fun a ha => (all a (Finset.mem_union_right _ ha)).2⟩⟩ }
  have live : f.NeBot := by
    apply Filter.neBot_iff.mpr
    intro eq
    have h0 : (∅ : Set (E × E)) ∈ f := by rw [eq]; exact Filter.mem_bot
    obtain ⟨O,hO,W,h⟩ := h0
    obtain ⟨p,hp⟩ := ok O hO W
    exact h hp
  refine ⟨f,live,⟨_,univ_mem,∅,fun _ h => h.1⟩,
    ⟨C,hc,_,univ_mem,∅,fun _ h => h.2.1⟩,U i,rad i,?_⟩
  intro a ha O hO
  let b : U i := ⟨a,ha⟩
  exact ⟨O,hO,{b},fun _ h => h.2.2 b (Finset.mem_singleton_self _)⟩

variable [IsTopologicalGroup E] [IsTopologicalGroup G]

theorem lift_wall_test (ext : Extension q) (fg : ZCompact.AlmostFG (Subgroup.center G))
    {U : I → Subgroup G} {C : Set G} (test : WallTest (MonoidHom.id G) U C) :
    WallTest q U (q ⁻¹' C) := by
  intro O ho W
  obtain ⟨B,hb,alt⟩ := test O ho W
  have bd : CompactModulo (Subgroup.center G) (B * (Subgroup.center G : Set G)) :=
    ⟨B,hb,Set.Subset.rfl⟩
  obtain ⟨D,hd,lift⟩ := lift_mod_center ext fg bd
  refine ⟨D,hd,fun e => ?_⟩
  rcases alt (q e) with h|⟨⟨a,b⟩,eq,mem,i,hi⟩
  · exact Or.inl (lift (show e ∈ q ⁻¹' (B * (Subgroup.center G : Set G)) from h))
  obtain ⟨d,hd'⟩ := ext.onto b
  have ha : q (e * d⁻¹) = a := by
    change a * b = q e at eq
    rw [map_mul,map_inv,hd',← eq,mul_inv_cancel_right]
  right
  refine ⟨(e*d⁻¹,d),inv_mul_cancel_right _ _,Set.mem_preimage.mpr (hd'.symm ▸ mem),i,?_⟩
  simp only [ha]
  exact hi

end CuspidalInduction.Cover
