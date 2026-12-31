import Langlands.Representation.CuspidalInduction.RealOrder
import Langlands.GroupScheme.Rational.RootProductStatement
/-! Ordered products of root blocks may be partitioned without ever
reordering a given word. Choose a suitable enumeration first, then
use the range statement for that enumeration. -/
noncomputable section
namespace CuspidalInduction
universe u v
variable {G : Type u} [Group G] {I : Type v}

theorem listSplit {m n : ℕ} (p : Fin (m + n) → G) :
    (List.ofFn p).prod = (List.ofFn (p ∘ Fin.castAdd n)).prod *
      (List.ofFn (p ∘ Fin.natAdd m)).prod := by
  rw [List.ofFn_add,List.prod_append]
  congr 2

theorem append_image {m n : ℕ} (f : Fin m → I) (g : Fin n → I) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.addCases ?_ ?_ j
    · intro k
      rw [Fin.append_left]
      exact Or.inl (Set.mem_range_self k)
    intro k
    rw [Fin.append_right]
    exact Or.inr (Set.mem_range_self k)
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨Fin.castAdd n j,by simp⟩
  exact ⟨Fin.natAdd m j,by simp⟩

theorem runs {S : Set I} (fin : S.Finite) {B : I → Set G}
    {L U V : Subgroup G} (hit : ∀ i ∈ S, B i ⊆ L ∨ B i ⊆ U ∨ B i ⊆ V)
    {g : G} (orders : ∀ n, ∀ a : Fin n → I, Set.range a = S →
      ∃ p : Fin n → G, (∀ j, p j ∈ B (a j)) ∧ (List.ofFn p).prod = g) :
    ∃ l ∈ L, ∃ a ∈ U, ∃ b ∈ V, l*(a*b) = g := by
  let F : Set I := {i | B i ⊆ L}
  let H : Set I := {i | B i ⊆ U}
  obtain ⟨k,f,_,hf⟩ := (fin.inter_of_left F).fin_param
  obtain ⟨m,a,_,ha⟩ := ((fin.sdiff (t := F)).inter_of_left H).fin_param
  obtain ⟨n,b,_,hb⟩ := (((fin.sdiff (t := F)).sdiff (t := H))).fin_param
  let v := Fin.append f (Fin.append a b)
  have cover : Set.range v = S := by
    unfold v
    rw [append_image,append_image,hf,ha,hb]
    ext i
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  obtain ⟨p,hp,e⟩ := orders _ v cover
  rw [listSplit,listSplit (p ∘ Fin.natAdd k)] at e
  refine ⟨_,?_,_,?_,_,?_,e⟩
  · apply L.list_prod_mem
    rw [List.forall_mem_ofFn_iff]
    intro j
    have h : f j ∈ S ∩ F := hf ▸ Set.mem_range_self j
    apply (show B (f j) ⊆ L from h.2)
    simpa [v] using hp (Fin.castAdd (m+n) j)
  · apply U.list_prod_mem
    rw [List.forall_mem_ofFn_iff]
    intro j
    have h : a j ∈ (S \ F) ∩ H := ha ▸ Set.mem_range_self j
    apply (show B (a j) ⊆ U from h.2)
    simpa [v] using hp (Fin.natAdd k (Fin.castAdd n j))
  apply V.list_prod_mem
  rw [List.forall_mem_ofFn_iff]
  intro j
  have h : b j ∈ (S \ F) \ H := hb ▸ Set.mem_range_self j
  apply ((hit _ h.1.1).resolve_left h.1.2).resolve_left h.2
  simpa [v] using hp (Fin.natAdd k (Fin.natAdd m j))

end CuspidalInduction
