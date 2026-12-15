import Langlands.Covering.KazhdanPatterson.KPFixedCentreBlockCover
import Langlands.Covering.KazhdanPatterson.PlaceSetRestriction

/-! # The compact block and outside fixed vectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open UnitaryOccurrence
open scoped Classical RestrictedProduct

variable {I P : Type} {G : I → Type} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i))
  (v : P ↪ I) (S : Set I) [Finite P] [Finite S]

local notation "R" => (Πʳ i, [G i, U i])

/-- Include the outside levels with identity in both finite blocks. -/
def kpTailIn : KPBlockTail U v S →* R :=
  (kpBlockMap U v S).comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _))

variable {v S} (hd : ∀ p, v p ∉ S)

include hd in
theorem kpTailIn_range : (kpTailIn U v S).range = kpOutsideLevel U (Set.range v ∪ S) := by
  have h (z : KPBlockTail U v S) : ∀ i ∈ Set.range v ∪ S, kpTailIn U v S z i = 1 := by
    rintro i (⟨p,rfl⟩|hi)
    · exact kpBlockMap.selected U (1,1,z) p
    · exact kpBlockMap.second U hd (1,1,z) ⟨i,hi⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨fun i => ?_,h z⟩
    by_cases hi : i ∈ Set.range v ∪ S
    · rw [h z i hi]
      exact (U i).one_mem
    exact kpBlockMap.mem_box U (1,1,z) ⟨i,hi⟩
  intro hx
  let z : KPBlockTail U v S := fun i => ⟨x i.val,hx.1 _⟩
  refine ⟨z,RestrictedProduct.ext _ _ fun i => ?_⟩
  by_cases hi : i ∈ Set.range v ∪ S
  · rw [h z i hi,hx.2 i hi]
  exact kpBlockMap.tail U (1,1,z) ⟨i,hi⟩

include hd in
theorem kpBlockMap_single [DecidableEq P] [DecidableEq I] (p : P) (g : G (v p)) :
    kpBlockMap U v S (Pi.mulSingle p g,1,1) = RestrictedProduct.mulSingle U (v p) g := by
  apply RestrictedProduct.ext
  intro i
  by_cases h : i ∈ Set.range v
  · obtain ⟨q,rfl⟩ := h
    rw [kpBlockMap.selected]
    by_cases hq : q = p
    · subst q
      simp
    dsimp only
    rw [Pi.mulSingle_eq_of_ne hq, RestrictedProduct.mulSingle_eq_of_ne U g (v.injective.ne hq)]
  rw [RestrictedProduct.mulSingle_eq_of_ne U g (fun e => h ⟨p,e.symm⟩)]
  by_cases e : i ∈ S
  · exact kpBlockMap.second U hd _ ⟨i,e⟩
  exact kpBlockMap.tail U _ ⟨i,fun h' => h'.elim h e⟩

include hd in
theorem kpBlockMap_second_eq {Q : Type} [Finite Q] {w : Q ↪ I} (hw : ∀ q, w q ∉ S)
    (b : ∀ i : S, G i.val) : kpBlockMap U v S (1,b,1) = kpBlockMap U w S (1,b,1) := by
  have aux {J : Type} [Finite J] (u : J ↪ I) (i : I) (hi : i ∉ S) :
      kpBlockMap U u S (1,b,1) i = 1 := by
    by_cases h : i ∈ Set.range u
    · obtain ⟨p,rfl⟩ := h
      exact kpBlockMap.selected U _ p
    exact kpBlockMap.tail U _ ⟨i,fun h' => h'.elim h hi⟩
  apply RestrictedProduct.ext
  intro i
  by_cases hi : i ∈ S
  · rw [kpBlockMap.second U hd _ ⟨i,hi⟩,kpBlockMap.second U hw _ ⟨i,hi⟩]
  rw [aux v i hi,aux w i hi]

namespace RestrictedProductCocycleData

variable {K : ∀ i, Subgroup (G i)} {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

local notation "L" => D.liftedLevel

include hd in
theorem restrictIn_kpTailIn (z : KPBlockTail L v S) :
    D.restrictIn Sᶜ (kpTailIn L v S z) = kpTailIn L v S z := by
  have h : kpTailIn L v S z ∈ kpOutsideLevel L (Set.range v ∪ S) :=
    kpTailIn_range L hd ▸ (show kpTailIn L v S z ∈ (kpTailIn L v S).range from ⟨z,rfl⟩)
  apply RestrictedProduct.ext
  intro i
  by_cases hi : i ∈ Sᶜ
  · exact D.restrictIn_apply_of_mem _ hi
  rw [D.restrictIn_apply_of_notMem _ hi,h.2 i (.inr (not_not.mp hi))]

include hd in
theorem fixedSpace_kpTailIn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : D.RestrictedLocalCovers →* (E →L[ℂ] E)) :
    fixedSpace (π.comp (D.restrictIn Sᶜ)) (kpTailIn L v S).range =
      fixedSpace (π.comp (D.restrictIn Sᶜ)) (kpOutsideLevel L (Set.range v)) := by
  rw [kpTailIn_range L hd]
  ext x
  rw [mem_fixedSpace,mem_fixedSpace]
  constructor
  · intro hx g hg
    have h : D.restrictIn Sᶜ g ∈ kpOutsideLevel L (Set.range v ∪ S) := by
      constructor
      · intro i
        by_cases hi : i ∈ Sᶜ
        · rw [D.restrictIn_apply_of_mem _ hi]
          exact hg.1 i
        rw [D.restrictIn_apply_of_notMem _ hi]
        exact (L i).one_mem
      rintro i (⟨p,rfl⟩|hi)
      · rw [D.restrictIn_apply_of_mem _ (show v p ∈ Sᶜ from hd p),hg.2 _ ⟨p,rfl⟩]
      exact D.restrictIn_apply_of_notMem _ (fun h => h hi)
    simpa only [MonoidHom.comp_apply,D.restrictIn_restrictIn] using hx _ h
  intro hx g hg
  exact hx _ ⟨hg.1,fun i hi => hg.2 i (.inl hi)⟩

end RestrictedProductCocycleData
end Langlands.KazhdanPatterson
